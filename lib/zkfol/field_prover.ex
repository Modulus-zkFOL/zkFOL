defmodule Zkfol.FieldProver do
  @moduledoc """
  I am the provers over a field, each behind a NIF: a split UAIR goes in, and out come the bytes
  of its statement and of a proof, which together are all a verifier needs.

  - `:plonky3` proves over Goldilocks or KoalaBear, on traces of up to `2^20` rows and `2^18`.
    It is the one that builds unasked.
  - `:stwo` proves over the field of `2^31 - 1`, on traces of up to about `2^16` rows. It is the
    fastest on long ones, and hides nothing.
  - `:halo2` proves over the scalars of the curve Pallas, on traces of up to `2^13` rows, or
    `2^8` where the rule reads a list. Its proofs are the smallest, two kilobytes for a
    contract's rule, and take the longest to make. They rest on discrete logarithms, where the
    others rest on a hash alone. The first proof of its size in a process, made or checked,
    takes up to two seconds more.
  - `:binius` proves with Binius64 over the binary field of `2^128` elements, on words of 64
    bits, on traces of up to `2^14` rows. A column of zeros and ones takes a bit a row, and a
    rule on such columns alone is checked 64 rows at once. It is the fastest on a contract's
    rule, and hides nothing.

  The last three build where `config :zkfol, stwo: true`, `halo2: true` and `binius: true` ask
  for them. A trace can be as long as that at 100 bits of security. A higher level or a wider
  rule leaves it less on a field of 31 bits, and a wider rule on Binius64, whose circuit grows
  with every cell.

  How large a number may be depends on the field. A comparison takes any that a statement can
  carry on Goldilocks, Pallas and the binary field, and those below `2^30` on KoalaBear and on
  Stwo. The statement
  of a private proof tells of the witness the length of each of its recursions and the values
  claimed, so there the rule alone sets the size: where it multiplies two private numbers, each
  has about 32 bits on Goldilocks and 15 on KoalaBear. What does not fit is refused.

  ### Public API

  - `built/0` names the provers that stand here.
  - `prove/3` proves a UAIR and checks the proof as its verifier would.
  - `verify/2` answers what a proof establishes, from the bytes alone.
  - `settings!/2` fills a prover's settings in, and raises at one that it does not take.
  """

  use TypedStruct

  import Bitwise

  alias Zkfol.FieldProver.Binius
  alias Zkfol.FieldProver.Halo2
  alias Zkfol.FieldProver.Plonky3
  alias Zkfol.FieldProver.Stwo
  alias Zkfol.Prover.Report
  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire

  @typedoc "A prover."
  @type name :: :plonky3 | :halo2 | :stwo | :binius

  @typedoc "The field a proof stands in: a prime one, or the binary one of `2^128` elements."
  @type field :: :goldilocks | :koala_bear | :pallas | :mersenne31 | :binary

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
    1 => {:plonky3, Plonky3, [:goldilocks, :koala_bear], true},
    2 => {:halo2, Halo2, [:pallas], true},
    3 => {:stwo, Stwo, [:mersenne31], false},
    4 => {:binius, Binius, [:binary], false}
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
