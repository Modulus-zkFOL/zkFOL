defmodule Zkfol.FieldProver do
  @moduledoc """
  I am the prover over a prime field, behind a NIF: a split UAIR goes in, and out come the bytes
  of its statement and of a proof, which together are all a verifier needs.

  `:plonky3` proves over Goldilocks or KoalaBear, and hides the witness when asked. The statement
  of a private proof tells of the witness the length of its derivation and the values claimed.
  How large a number may be is therefore set by the rule: where it multiplies two private ones,
  each has about 32 bits on Goldilocks and 15 on KoalaBear, and a larger one is refused.

  ### Public API

  - `built/0` names the provers that stand here.
  - `prove/3` proves a UAIR and checks the proof as its verifier would.
  - `verify/2` answers what a proof establishes, from the bytes alone.
  - `settings!/2` fills a prover's settings in, and raises at one that it does not take.
  """

  use TypedStruct

  import Bitwise

  alias Zkfol.FieldProver.Plonky3
  alias Zkfol.Prover.Report
  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire

  @typedoc "A prover."
  @type name :: :plonky3

  @typedoc "The prime field a proof stands in."
  @type field :: :goldilocks | :koala_bear

  @typedoc """
  A setting: the field, one that the prover has; whether the proof hides the witness; and the
  bits of security the proof must reach, 100 at least.
  """
  @type option :: {:field, field()} | {:private, boolean()} | {:security_bits, pos_integer()}

  @typedoc "Every setting, stated."
  @type settings :: %{field: field(), private: boolean(), security_bits: pos_integer()}

  # Each prover by the number a statement gives it, with its fields, the one it takes unasked
  # first, and whether it can hide a witness.
  @provers %{
    1 => {:plonky3, Plonky3, [:goldilocks, :koala_bear], true}
  }

  typedstruct module: Proven, enforce: true do
    @typedoc """
    What a proof establishes, read off its statement: at the settings beside them, some
    witness satisfies the program with these public columns. There is one for each value
    claimed, and it holds that value in every cell.
    """
    field(:public, [[integer()]])
    field(:field, Zkfol.FieldProver.field())
    field(:security_bits, pos_integer())
    field(:private, boolean())
  end

  @doc "I am the provers that stand here: those that `config :zkfol` builds or leaves in."
  @spec built() :: [name()]
  def built,
    do: for({_number, {name, native, _fields, _private}} <- @provers, native.built?(), do: name)

  @doc """
  I prove `uair` on `prover` and check the proof as its verifier would. Settings not given are
  the prover's first field, no privacy and 100 bits.
  """
  @spec prove(Uair.t(), name(), [option()]) :: {:ok, Report.t()} | {:error, Refusal.t()}
  def prove(uair, prover, opts \\ []) do
    settings = settings!(prover, opts)
    {native, _fields, _private} = native(prover)
    num_vars = Uair.num_vars(uair)

    with {:ok, claims} <- Uair.claimed(uair),
         {:ok, {spec, columns}} <- Wire.payload(uair),
         cells = for(column <- columns, v <- column, into: <<>>, do: <<v::signed-64>>),
         {:ok, {statement, proof}, prove_ms} <-
           timed(fn -> native.prove(spec, cells, 1 <<< num_vars, settings) end),
         {:ok, proven, verify_ms} <- timed(fn -> native.verify(statement, proof) end) do
      {:ok,
       %Report{
         prove_ms: prove_ms,
         verify_ms: verify_ms,
         num_vars: num_vars,
         public_cols: uair.num_public,
         proof_bytes: byte_size(proof),
         backend: native.backend(),
         claims: claims,
         proof: proof,
         statement: statement,
         field: proven.field,
         security_bits: proven.security_bits,
         private: proven.private
       }}
    end
  end

  @doc """
  I am the settings of `opts` for `prover`, each one not given at its default. A setting the NIF
  could not read is raised here and by name, since what the NIF raises holds its arguments, the
  witness among them.
  """
  @spec settings!(name(), [option()]) :: settings()
  def settings!(prover, opts) do
    {_native, [first | _] = fields, hides} = native(prover)
    defaults = [field: first, private: false, security_bits: 100]
    settings = opts |> Keyword.validate!(defaults) |> Map.new()

    unless settings.field in fields and settings.private in [false, hides] and
             settings.security_bits in 0..0xFFFF_FFFF do
      raise ArgumentError,
            "for #{inspect(prover)}, field: is one of #{inspect(fields)}, private: one of " <>
              "#{inspect(Enum.uniq([false, hides]))} and security_bits: a number of bits, " <>
              "not #{inspect(settings)}"
    end

    settings
  end

  @doc "I check `proof` against `statement`, on the prover it names, and say what they establish."
  @spec verify(binary(), binary()) :: {:ok, Proven.t()} | {:error, Refusal.t()}
  def verify(<<"ZKFP", 1, number, _rest::binary>> = statement, proof)
      when is_map_key(@provers, number) do
    {_name, native, _fields, _private} = @provers[number]
    native.verify(statement, proof)
  end

  def verify(_statement, _proof) do
    said = "not a field prover's statement: it should begin ZKFP, version 1 and a known prover"
    {:error, {:statement_unread, %{said: said}}}
  end

  @spec native(name()) :: {module(), [field()], boolean()}
  defp native(prover) do
    found =
      for {_number, {^prover, native, fields, private}} <- @provers,
          do: {native, fields, private}

    case found do
      [native] -> native
      [] -> raise ArgumentError, "no prover is called #{inspect(prover)}"
    end
  end

  @spec timed((-> {:ok, answer} | {:error, Refusal.t()})) ::
          {:ok, answer, float()} | {:error, Refusal.t()}
        when answer: var
  defp timed(act) do
    {us, answer} = :timer.tc(act)
    with {:ok, value} <- answer, do: {:ok, value, us / 1000}
  end
end
