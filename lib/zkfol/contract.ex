defmodule Zkfol.Contract do
  @moduledoc """
  I am everything a contract box needs: a rule that sees the transaction spending it.

  A box `Zkfol.Spend` builds is opened by whoever holds a witness, and the statement is
  the spender's to bring whole. A contract's public columns are not the spender's: each
  is bound to a fact of the spending transaction, and the node writes it. So the box
  commits to two things, the rule and the facts its columns hold, and a spend carries
  both beside a proof made at the facts its own transaction has.

  ### Public API

  - `build/3` produces the commitment, the rule, the descriptor and the proof.

  ### What goes where

  The `commitment` is what a box is created with. It does not move with the spend:
  every context a rule is solved at, down any of its clauses, emits the same rule and
  the same descriptor. The `rule` is the statement `Zkfol.Uair.Wire` writes with its
  public cells cut off the end, and travels in context extension variable 0; the
  `descriptor` in variable 1; the `proof` in the spending proof field.

  The node derives the `facts` from the transaction, writes each at every cell of its
  column after the rule, and verifies the proof against those bytes, which are the
  `statement` here. A transaction whose facts differ from the ones a proof was made at
  is a different statement, and the proof does not open it.

  ### What a rule may be

  The trace is one column. A fact is one number and the node fills a column with it, so
  a rule that walks a trace has cells no fact names and is refused at its length.

  A binding is one fact to one scalar parameter. The rule's presence is opened before
  them and bound to `:one`, because at zero every clause of the rule is switched off
  and the prover must not be the one to write it. That holds with no bindings at all:
  a rule that sees nothing of its spend is still the node's to claim.

  A fact is under `2^62`, and so is every cell the rule works out from its facts. The
  statement declares i64 cells, the prover takes a trace there only while every value of
  it is under that bound, and `Zkfol.Uair.Wire` refuses to write any other. The bound is
  on every fact the descriptor lists, read by the clause a spend goes down or not.

  A fact no constraint takes up is refused: the rule would hold for every value of it,
  which is never what binding it meant. A fact one clause reads and another does not is
  the rule's business; `Examples.EContract` sweeps which those are.
  """

  use TypedStruct

  import Bitwise

  alias Zkfol.Alloc
  alias Zkfol.Context
  alias Zkfol.Interpretation
  alias Zkfol.Lay
  alias Zkfol.Prover
  alias Zkfol.Refusal
  alias Zkfol.Statement
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire

  @tag "ZKFC"
  @version 1
  @len 1

  typedstruct enforce: true do
    @typedoc "A contract spend's parts, and the numbers worth seeing while authoring one."
    field(:commitment, binary())
    field(:rule, binary())
    field(:descriptor, binary())
    field(:facts, [{Context.fact(), non_neg_integer()}])
    field(:statement, binary())
    field(:proof, binary())
    field(:num_vars, pos_integer())
    field(:num_cols, non_neg_integer())
    field(:prove_ms, float())
    field(:verify_ms, float())
    field(:backend, String.t())
  end

  @typedoc "One parameter of the root relation, and the fact the node fills it with."
  @type binding :: {Lay.parameter(), Context.fact()}

  @doc """
  I build the spend of a solved `statement` whose root parameters `bindings` hand to the
  node: the commitment a box carries, and the rule, descriptor and proof that open it.

  The facts come back beside the value each was proved at, in the descriptor's order,
  the presence first. They are what the spending transaction has to make true, and a
  wallet compares them with the transaction it is about to sign.
  """
  @spec build(Statement.t(), [binding()], name: term()) :: {:ok, t()} | {:error, Refusal.t()}
  def build(statement = %Statement{}, bindings, opts \\ []) do
    name = Keyword.get(opts, :name, :contract)

    with {:ok, claims, facts} <- bound(statement, bindings),
         {:ok, descriptor} <- Context.descriptor(facts),
         {:ok, uair} <-
           Uair.emit(Statement.pred(statement), Statement.witness(statement), claims, @len),
         :ok <- read(uair, claims, facts),
         {:ok, bytes} <- Wire.encode(uair),
         {:ok, report, _intent} <- Prover.prove_uair(uair, name: name, timeout: :infinity) do
      values = for [value | _same] <- Enum.take(uair.columns, uair.num_public), do: value
      cells = 8 * length(values) * (1 <<< Uair.num_vars(uair))
      rule = binary_part(bytes, 0, byte_size(bytes) - cells)

      {:ok,
       %__MODULE__{
         commitment:
           Wire.digest(<<@tag, @version, byte_size(rule)::32, rule::binary, descriptor::binary>>),
         rule: rule,
         descriptor: descriptor,
         facts: Enum.zip(facts, values),
         statement: bytes,
         proof: report.proof,
         num_vars: Uair.num_vars(uair),
         num_cols: Uair.num_cols(uair),
         prove_ms: report.prove_ms,
         verify_ms: report.verify_ms,
         backend: report.backend
       }}
    end
  end

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  # The claims in column order beside the fact each holds: the presence first, as one,
  # then a cell to a binding. The node writes a column from one fact, so a binding that
  # opens no cell of its own, or several, or one another binding opened, is refused.
  @spec bound(Statement.t(), [binding()]) ::
          {:ok, [Interpretation.claim()], [Context.fact()]} | {:error, Refusal.t()}
  defp bound(statement, bindings) do
    {parameters, facts} = Enum.unzip(bindings)
    alloc = Statement.alloc(statement)
    presence = {"in", Alloc.presence(alloc, Alloc.root(alloc).name), @len}

    with {:ok, opened} <- Statement.opened(statement, parameters) do
      cells = Enum.reject(Statement.claims(opened), &match?({"in", _row, _x}, &1))
      rows = for {_label, row, _x} <- [presence | cells], do: row

      if length(cells) == length(facts) and rows == Enum.uniq(rows) do
        {:ok, [presence | cells], [:one | facts]}
      else
        {:error,
         {:binding_not_one_cell,
          %{bindings: length(facts), opened: for({label, _row, _x} <- cells, do: label)}}}
      end
    end
  end

  # A column the program never takes up is a fact the rule holds for every value of.
  @spec read(Uair.t(), [Interpretation.claim()], [Context.fact()]) ::
          :ok | {:error, Refusal.t()}
  defp read(%Uair{program: program}, claims, facts) do
    taken = MapSet.new(for {:up, column} <- program, do: column)

    claims
    |> Enum.zip(facts)
    |> Enum.with_index()
    |> Refusal.refute(&(elem(&1, 1) not in taken), fn {{{label, _row, _x}, fact}, _column} ->
      {:fact_unread, %{claim: label, fact: fact}}
    end)
  end
end
