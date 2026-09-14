defmodule Zkfol.Spend do
  @moduledoc """
  I am everything a Modulus spend needs, from a predicate and a witness.

  A box is locked by 32 bytes and opened by two things the spender supplies: the
  statement, and a proof of it. Producing those was possible only by calling four
  modules in the right order and reaching into a prover report, which is to say it
  was not possible for anyone who had not written them. This is the one call.

  ### Public API

  - `build/3` produces the commitment, the statement and the proof.
  - `hex/1` writes one out as the three hex strings a transaction carries.

  ### What goes where

  The `commitment` is what a box is created with: it locks the box, and the node
  refuses any spend whose statement does not hash to it. The `statement` travels in
  context extension variable 0, and the `proof` in the input's spending proof
  field, deflated when the proposition says so. `Zkfol.Uair.Wire` writes the
  statement and `ModulusStatement` on the node side checks it.

  A `len` is required rather than inferred. The trace length is the statement's,
  not the witness's, and a box committed at one length is not opened by a
  derivation of another; `Zkfol.Uair.emit/4` refuses the mismatch rather than
  sizing to it.
  """

  use TypedStruct

  alias Zkfol.Interpretation
  alias Zkfol.Prover
  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire

  typedstruct enforce: true do
    @typedoc "A spend's three parts, and the numbers worth seeing while authoring one."
    field(:commitment, binary())
    field(:statement, binary())
    field(:proof, binary())
    field(:len, pos_integer())
    field(:num_vars, pos_integer())
    field(:num_cols, non_neg_integer())
    field(:claims, [{String.t(), non_neg_integer()}])
    field(:prove_ms, float())
    field(:verify_ms, float())
    field(:backend, String.t())
  end

  @typedoc "What `build/3` takes: the claims to publish and the trace length to stand at."
  @type option ::
          {:claims, [Interpretation.claim()]}
          | {:len, pos_integer()}
          | {:name, term()}

  @doc """
  I build the spend: emit the statement at the declared length, prove it, and hand
  back the commitment a box must carry along with the bytes that open it.

  The proof is verified before it is returned, because the prover verifies what it
  produces and a spend nobody has checked is not worth carrying to a node.
  """
  @spec build(Zkfol.Ast.pred(), Interpretation.t(), [option()]) ::
          {:ok, t()} | {:error, Refusal.t()}
  def build(pred, witness, opts \\ []) do
    claims = Keyword.get(opts, :claims, [])
    len = Keyword.get(opts, :len, Interpretation.len(witness))

    with {:ok, uair} <- Uair.emit(pred, witness, claims, len),
         {:ok, statement} <- Wire.encode(uair),
         {:ok, report, _intent} <-
           Prover.prove_uair(uair, name: Keyword.get(opts, :name, :spend), timeout: :infinity) do
      {:ok,
       %__MODULE__{
         commitment: Wire.digest(statement),
         statement: statement,
         proof: report.proof,
         len: uair.len,
         num_vars: Uair.num_vars(uair),
         num_cols: Uair.num_cols(uair),
         claims: report.claims,
         prove_ms: report.prove_ms,
         verify_ms: report.verify_ms,
         backend: report.backend
       }}
    end
  end

  @doc "I am the spend as the three hex strings a transaction carries."
  @spec hex(t()) :: %{commitment: String.t(), statement: String.t(), proof: String.t()}
  def hex(%__MODULE__{} = spend) do
    %{
      commitment: Base.encode16(spend.commitment, case: :lower),
      statement: Base.encode16(spend.statement, case: :lower),
      proof: Base.encode16(spend.proof, case: :lower)
    }
  end
end
