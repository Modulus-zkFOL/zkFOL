defmodule Zkfol.Plonky3 do
  @moduledoc """
  I am the Plonky3 prover behind a NIF: a split UAIR goes in, and out come the bytes of its
  statement over a prime field and of a proof, which together are all a verifier needs.

  The statement of a private proof tells of the witness the length of its derivation and the
  values claimed. How large a number may be is therefore set by the rule: where it multiplies
  two private ones, each has about 32 bits on Goldilocks and 15 on KoalaBear, and a larger one
  is refused.

  ### Public API

  - `prove/2` proves a UAIR and checks the proof as its verifier would.
  - `verify/2` answers what a proof establishes, from the bytes alone.
  - `settings!/1` fills the settings in, and raises at one that is none.
  """

  use TypedStruct

  import Bitwise

  alias Zkfol.Plonky3.Native
  alias Zkfol.Prover.Report
  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire

  @typedoc "The prime field a proof stands in."
  @type field :: :goldilocks | :koala_bear

  @typedoc """
  A setting: the field; whether the proof hides the witness; and the proven bits of security
  the proof must reach, 100 at least.
  """
  @type option :: {:field, field()} | {:private, boolean()} | {:security_bits, pos_integer()}

  @typedoc "Every setting, stated."
  @type settings :: %{field: field(), private: boolean(), security_bits: pos_integer()}

  @defaults [field: :goldilocks, private: false, security_bits: 100]

  typedstruct module: Proven, enforce: true do
    @typedoc """
    What a proof establishes, read off its statement: at the settings beside them, some
    witness satisfies the program with these public columns. There is one for each value
    claimed, and it holds that value in every cell.
    """
    field(:public, [[integer()]])
    field(:field, Zkfol.Plonky3.field())
    field(:security_bits, pos_integer())
    field(:private, boolean())
  end

  @doc """
  I prove `uair` and check the proof as its verifier would. Settings not given are the
  Goldilocks field, no privacy and 100 bits.
  """
  @spec prove(Uair.t(), [option()]) :: {:ok, Report.t()} | {:error, Refusal.t()}
  def prove(uair, opts \\ []) do
    settings = settings!(opts)
    num_vars = Uair.num_vars(uair)

    with {:ok, claims} <- Uair.claimed(uair),
         {:ok, {spec, columns}} <- Wire.payload(uair),
         cells = for(column <- columns, v <- column, into: <<>>, do: <<v::signed-64>>),
         {:ok, {statement, proof}, prove_ms} <-
           timed(fn -> Native.prove(spec, cells, 1 <<< num_vars, settings) end),
         {:ok, proven, verify_ms} <- timed(fn -> verify(statement, proof) end) do
      {:ok,
       %Report{
         prove_ms: prove_ms,
         verify_ms: verify_ms,
         num_vars: num_vars,
         public_cols: uair.num_public,
         proof_bytes: byte_size(proof),
         backend: Native.backend(),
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
  I am the settings of `opts`, each one not given at its default. A setting the NIF could not
  read is raised here and by name, since what the NIF raises holds its arguments, the witness
  among them.
  """
  @spec settings!([option()]) :: settings()
  def settings!(opts) do
    settings = opts |> Keyword.validate!(@defaults) |> Map.new()

    unless settings.field in [:goldilocks, :koala_bear] and is_boolean(settings.private) and
             settings.security_bits in 0..0xFFFF_FFFF do
      raise ArgumentError,
            "field: is :goldilocks or :koala_bear, private: a boolean and security_bits: a " <>
              "number of bits, not #{inspect(settings)}"
    end

    settings
  end

  @doc "I check `proof` against `statement`, and answer what the two establish."
  @spec verify(binary(), binary()) :: {:ok, Proven.t()} | {:error, Refusal.t()}
  defdelegate verify(statement, proof), to: Native

  @spec timed((-> {:ok, answer} | {:error, Refusal.t()})) ::
          {:ok, answer, float()} | {:error, Refusal.t()}
        when answer: var
  defp timed(act) do
    {us, answer} = :timer.tc(act)
    with {:ok, value} <- answer, do: {:ok, value, us / 1000}
  end
end
