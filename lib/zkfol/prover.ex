defmodule Zkfol.Prover do
  @moduledoc """
  I am the one actor the Zinc+ NIF answers to, journaling each intent and the verdict that
  settles it on the log. A field prover answers whoever calls it, and I journal that too.
  """

  use GenServer
  use EventBroker.DefFilter
  use TypedStruct

  alias Zkfol.Ast
  alias Zkfol.FieldProver
  alias Zkfol.Interpretation
  alias Zkfol.Log
  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.ZincPlus

  @typedoc "Who proves: Zinc+ over the integers, or a field prover and its settings."
  @type choice :: :zinc_plus | FieldProver.name() | {FieldProver.name(), [FieldProver.option()]}

  # Who proves where nobody is named.
  @default :plonky3

  deffilter Settled, intent: pos_integer() do
    %EventBroker.Event{body: %Zkfol.Log.Event{basedon: ^intent}} -> true
    _ -> false
  end

  typedstruct module: Report, enforce: true do
    @moduledoc """
    I am the verdict as a value: the NIF's measurements and the claims read in the clear.
    I exist only where the proof verified.
    """

    field(:prove_ms, float())
    field(:verify_ms, float())
    field(:num_vars, non_neg_integer())
    field(:public_cols, non_neg_integer())
    field(:proof_bytes, non_neg_integer())
    field(:backend, String.t())
    field(:claims, [{String.t(), non_neg_integer()}])
    # The proof itself. `proof_bytes` is its length, kept because every measurement
    # reads it and none of them wants the bytes.
    field(:proof, binary())
    # What a field prover adds: the bytes its verifier reads beside the proof, the field the
    # proof stands in, its bits of security, and whether it hides the witness.
    field(:statement, binary(), enforce: false)
    field(:field, FieldProver.field(), enforce: false)
    field(:security_bits, pos_integer(), enforce: false)
    field(:private, boolean(), enforce: false, default: false)
  end

  @spec start_link(term()) :: GenServer.on_start()
  def start_link(_opts), do: GenServer.start_link(__MODULE__, %{}, name: __MODULE__)

  @doc """
  I emit and prove `pred` on `witness`; `opts` takes `:prover`, `:name`, `:basedon`,
  `:claims`, `:len`.

  `:len` declares the trace length the statement stands for, and a witness of another
  length is refused. Without it the witness's own length is taken.
  """
  @spec prove(Ast.pred(), Interpretation.t(), keyword()) ::
          {:ok, Report.t(), pos_integer()} | {:error, Refusal.t()}
  def prove(pred, witness, opts \\ []) do
    opts = validate!(opts)
    {claims, len} = {Keyword.get(opts, :claims, []), Keyword.get(opts, :len)}
    shape = opts |> Keyword.fetch!(:prover) |> shape()

    with {:ok, uair} <- Uair.emit(pred, witness, claims, len, shape),
         do: prove_uair(uair, opts)
  end

  @doc """
  I am `opts`, held to what their prover takes, with Plonky3 as their prover where they name
  none. I raise at any other option. It would be dropped without a word, and it could be a
  `private:` that stands beside `prover:` and not in it.
  """
  @spec validate!(keyword()) :: keyword()
  def validate!(opts) do
    opts = Keyword.put_new(opts, :prover, @default)
    taken = [:prover, :name, :basedon, :claims, :len]

    case chosen(opts) do
      :zinc_plus ->
        Keyword.validate!(opts, taken ++ [:timeout, :export, :unchecked])

      {field_prover, settings} ->
        FieldProver.settings!(field_prover, settings)
        Keyword.validate!(opts, taken)
    end
  end

  @doc "I am the shape of UAIR a prover takes: Zinc+ the one a box commits to, a field the split."
  @spec shape(choice()) :: Uair.shape()
  def shape(:zinc_plus), do: :summed
  def shape(_field_prover), do: :split

  @doc """
  I prove `uair` through the log, on the `t:choice/0` that `:prover` is, and without one on
  the prover its shape is for: Zinc+ for a summed one and Plonky3 for a split one. `opts` also
  takes `:name` and `:basedon`, and for Zinc+ `:timeout` and the transport's own.
  """
  @spec prove_uair(Uair.t(), keyword()) ::
          {:ok, Report.t(), pos_integer()} | {:error, Refusal.t()}
  def prove_uair(uair, opts \\ []) do
    opts = opts |> Keyword.put_new(:prover, taker(uair.shape)) |> validate!()
    id = Log.push({:prove_requested, Keyword.get(opts, :name)}, Keyword.get(opts, :basedon))

    case chosen(opts) do
      :zinc_plus -> queued(uair, id, opts)
      {prover, settings} -> answered(FieldProver.prove(uair, prover, settings), id)
    end
  end

  @spec taker(Uair.shape()) :: choice()
  defp taker(:summed), do: :zinc_plus
  defp taker(:split), do: @default

  @spec chosen(keyword()) :: :zinc_plus | {FieldProver.name(), [FieldProver.option()]}
  defp chosen(opts) do
    case Keyword.fetch!(opts, :prover) do
      :zinc_plus ->
        :zinc_plus

      prover when is_atom(prover) ->
        {prover, []}

      {prover, settings} when is_atom(prover) and is_list(settings) ->
        {prover, settings}

      other ->
        raise ArgumentError,
              "prover: is a name, alone or with settings as in {:plonky3, private: true}, " <>
                "not #{inspect(other)}"
    end
  end

  @spec queued(Uair.t(), pos_integer(), keyword()) ::
          {:ok, Report.t(), pos_integer()} | {:error, Refusal.t()}
  defp queued(uair, id, opts) do
    filter = [%Settled{intent: id}]
    EventBroker.subscribe_me(filter)

    try do
      with :ok <- run(uair, id, opts),
           do: settled(id, Keyword.get(opts, :timeout, 60_000))
    after
      EventBroker.unsubscribe_me(filter)
      drained(id)
    end
  end

  # A field prover answers its caller, so its verdict is journaled here and not awaited.
  @spec answered({:ok, Report.t()} | {:error, Refusal.t()}, pos_integer()) ::
          {:ok, Report.t(), pos_integer()} | {:error, Refusal.t()}
  defp answered({:ok, report}, id) do
    Log.push({:proved, report}, id)
    {:ok, report, id}
  end

  defp answered({:error, reason} = refusal, id) do
    Log.push({:prove_failed, reason}, id)
    refusal
  end

  # The NIF hands the proof back as a list of bytes, because that is what rustler
  # makes of a `Vec<u8>`, and every consumer wants a binary. Converted here, once,
  # rather than at each of them.
  @spec reported(map(), [{String.t(), non_neg_integer()}]) :: Report.t()
  defp reported(report, claims) do
    report
    |> Map.put(:claims, claims)
    |> Map.update!(:proof, &:erlang.list_to_binary/1)
    |> then(&struct!(Report, &1))
  end

  # Only this intent's verdict, so one lingering from an abandoned wait is never heard here.
  @spec settled(pos_integer(), timeout()) ::
          {:ok, Report.t(), pos_integer()} | {:error, Refusal.t()}
  defp settled(id, timeout) do
    receive do
      %EventBroker.Event{body: %Log.Event{basedon: ^id, body: {:proved, report}}} ->
        {:ok, report, id}

      %EventBroker.Event{body: %Log.Event{basedon: ^id, body: {:prove_failed, reason}}} ->
        {:error, reason}
    after
      timeout -> {:error, {:prover_timeout, %{intent: id}}}
    end
  end

  @spec drained(pos_integer()) :: :ok
  defp drained(id) do
    receive do
      %EventBroker.Event{body: %Log.Event{basedon: ^id}} -> drained(id)
    after
      0 -> :ok
    end
  end

  @spec run(Uair.t(), pos_integer(), keyword()) :: :ok | {:error, Refusal.t()}
  defp run(uair, intent, opts), do: GenServer.call(__MODULE__, {:run, uair, intent, opts})

  @impl true
  def init(inflight) do
    # Trap exits so terminate/2 settles the verdicts owed at death.
    Process.flag(:trap_exit, true)
    {:ok, inflight}
  end

  @impl true
  def handle_call({:run, uair, intent, opts}, _from, inflight) do
    with {:ok, claims} <- Uair.claimed(uair),
         {:ok, req} <- ZincPlus.request(uair, opts) do
      {:reply, :ok, Map.put(inflight, req, {intent, claims})}
    else
      {:error, reason} = error ->
        Log.push({:prove_failed, reason}, intent)
        {:reply, error, inflight}
    end
  end

  @impl true
  def handle_info({:zinc_plus, req, result}, inflight) do
    case Map.pop(inflight, req) do
      {nil, inflight} ->
        {:noreply, inflight}

      {{intent, claims}, inflight} ->
        case result do
          {:ok, report} ->
            Log.push({:proved, reported(report, claims)}, intent)

          {:error, reason} ->
            Log.push({:prove_failed, Refusal.from_backend(reason)}, intent)
        end

        {:noreply, inflight}
    end
  end

  @impl true
  def terminate(_reason, inflight) do
    for {_req, {intent, _claims}} <- inflight do
      Log.push({:prove_failed, {:prover_died, %{}}}, intent)
    end
  end
end
