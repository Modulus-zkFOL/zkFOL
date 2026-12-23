defmodule Examples.EUair do
  @moduledoc "I am the prover boundary's evidence: what it refuses, and the shapes it emits."

  use ExExample
  use Zkfol

  import Bitwise
  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EAst
  alias Examples.EFacts
  alias Examples.EForgery
  alias Examples.EUser
  alias Zkfol.Ast
  alias Zkfol.Interpretation
  alias Zkfol.Log
  alias Zkfol.Pipeline
  alias Zkfol.Prover
  alias Zkfol.Refusal
  alias Zkfol.Semantics
  alias Zkfol.Statement
  alias Zkfol.Uair
  alias Zkfol.Uair.Wire
  alias Zkfol.ZincPlus

  defrel selected_when(enabled, cells) do
    array([2], cells)
    selected(enabled, cells)
  end

  defrel selected(0, cells)

  defrel selected(1, cells) do
    permutation(2, cells)
  end

  defrel apart(cells) do
    array([3], cells)
    all_distinct(cells)
  end

  @doc "Distinct private values prove through a sorted copy; a repeat is refused before the prover."
  @spec private_distinctness() :: Prover.Report.t()
  example private_distinctness do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [apart()], args: [[5, 9, 2]]})

    pred = Statement.pred(statement)
    witness = Statement.witness(statement)
    {:ok, uair} = Uair.emit(pred, witness)
    assert uair.selected_lookups == []
    assert [%ZincPlus.Permuted{pairs: pairs}] = uair.permuted_lookups
    assert length(pairs) == uair.len
    {:ok, report, _id} = Prover.prove_uair(uair, name: :apart)

    {:ok, claims} = Zkfol.Lay.claims(Statement.lay(statement), [1])
    [{_name, row, column} | _rest] = for {"apart.cells", _, _} = claim <- claims, do: claim
    repeated = EAst.tamper(witness, row, column, 9)
    refute Semantics.valid?(pred, repeated)
    assert {:error, {:witness_unsatisfies_schedule, _column}} = Uair.emit(pred, repeated)
    report
  end

  @doc "An inactive selection cannot replace the values an act opens."
  @spec selections_preserve_openings() :: [Prover.Report.t()]
  example selections_preserve_openings do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [selected_when()], args: [0, [2, 2]]})

    {:ok, opened} = Statement.opened(statement, [1, 2])

    assert {:ok, inactive} =
             Uair.emit(
               Statement.pred(opened),
               Statement.witness(opened),
               Statement.claims(opened)
             )

    assert {:ok, claims} = Uair.claimed(inactive)
    assert for({"selected_when.cells", value} <- claims, do: value) == [2, 2]
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(inactive)

    for enabled <- [0, 1] do
      {:ok, statement, _trace} =
        Pipeline.run(EUser.plain(), %Statement{rels: [selected_when()], args: [enabled, [2, 1]]})

      {:ok, opened} = Statement.opened(statement, [1, 2])
      claims = Statement.claims(opened)
      witness = Statement.witness(opened)
      expected = for {name, i, x} <- claims, do: {name, Interpretation.at(witness, i, x)}
      assert {:ok, uair} = Uair.emit(Statement.pred(opened), witness, claims)
      assert Uair.claimed(uair) == {:ok, expected}
      assert {:ok, report, _id} = Prover.prove_uair(uair)
      assert report.claims == expected
      report
    end
  end

  @doc "A report reads its values from the public columns Zinc+ verifies."
  @spec reported_claims_come_from_public_columns() :: Prover.Report.t()
  example reported_claims_come_from_public_columns do
    statement = EUser.fibonacci()
    {:ok, [{_name, result, column} | _]} = Zkfol.Lay.claims(Statement.lay(statement), [2])

    {:ok, uair} =
      Uair.emit(Statement.pred(statement), Statement.witness(statement), [{"fib", result, column}])

    assert Uair.claimed(uair) == {:ok, [{"fib", 21}]}
    [{"fib", row, ^column}] = uair.claims

    retargeted = %{uair | claims: [{"fib", row, column + 1}]}
    {:ok, report, _intent} = Prover.prove_uair(retargeted)
    assert report.claims == [{"fib", 13}]
    report
  end

  @doc "I take the plain route on purpose: the trace's own values need int768, past any field."
  @spec big_values_prove(pos_integer()) :: Log.Run.t()
  example big_values_prove(n \\ 98) do
    route = EUser.plain()
    source = %Statement{rels: [EFacts.factorial()], args: [n]}
    ran = Zkfol.compile(source, pipeline: route, prover: :zinc_plus)

    assert %Prover.Report{} = report = Log.report(Log.snapshot(), ran)
    assert report.backend =~ "int768"
    ran
  end

  @doc "Pointer bounds keep their degree as the trace grows; forged bounds fail at the prover."
  @spec pointer_bounds_have_fixed_degree() :: Uair.t()
  example pointer_bounds_have_fixed_degree do
    emitted =
      for len <- [8, 65] do
        values = Enum.to_list(1..len)
        pointers = tl(values) ++ [1]
        witness = Interpretation.new([values, pointers, pointers])
        pred = Ast.eq(Ast.cell(1, 2), Ast.cell(3))
        {:ok, uair} = Uair.emit(pred, witness)
        assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)

        {:ok, alternatives} = Uair.emit(Ast.disj([pred, Ast.eq(Ast.cell(3), 0)]), witness)
        assert alternatives.degree == 4
        assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(alternatives)
        uair
      end

    [short, long] = emitted
    assert short.degree == long.degree
    assert long.degree < ZincPlus.pcs_params().degree
    [%{row: pointer, bit_rows: [bit | _]}] = long.mode.reads
    [{^pointer, [{^pointer, 8}]}, {slack, [{slack, 8}]}] = long.limbs

    for {row, value} <- [{pointer, 0}, {pointer, long.len + 1}, {slack, 2 ** 8}, {bit, 2}] do
      forged = List.update_at(long.columns, row, &List.replace_at(&1, 0, value))
      assert {:error, _refusal} = Prover.prove_uair(%{long | columns: forged})
    end

    # The final cube row is exempt from the polynomial, but the lookup holds it there too.
    forged = List.update_at(long.columns, slack, &List.replace_at(&1, -1, 2 ** 8))
    assert {:error, {:prover_failed, _}} = Prover.prove_uair(%{long | columns: forged})

    # The slack's own equation is stated a row back as well, so even without its lookup the
    # slack cannot leave its pointer at that row.
    assert {:error, {:verifier_rejected, _}} =
             Prover.prove_uair(%{long | columns: forged, limbs: [hd(long.limbs)]})

    # The bits are spelled a row back too. Setting the exempt row's top bit keeps every bit
    # Boolean but names another cube row, and a result moved to what that row holds keeps the
    # read itself whole, so only the spelling refuses it, at the row before, where the program
    # still applies.
    [%{value_row: value, bit_rows: bits, result_row: result}] = long.mode.reads
    top = List.last(bits)
    exempt = fn column -> long.columns |> Enum.at(column) |> List.last() end
    assert exempt.(top) == 0

    address =
      bits
      |> Enum.with_index()
      |> Enum.map(fn {b, nu} -> if(b == top, do: 1, else: exempt.(b)) * 2 ** nu end)
      |> Enum.sum()

    held = long.columns |> Enum.at(value) |> Enum.at(address)

    misspelled =
      long.columns
      |> List.update_at(top, &List.replace_at(&1, -1, 1))
      |> List.update_at(result, &List.replace_at(&1, -1, held))

    refute Uair.holds?(%{long | columns: misspelled})

    assert {:error, {:verifier_rejected, %{said: said}}} =
             Prover.prove_uair(%{long | columns: misspelled})

    assert said =~ "AssertZero"

    long
  end

  @doc "A branch reading a column back holds only where that column is in the trace."
  @spec reads_back_inside_the_trace() :: Uair.t()
  example reads_back_inside_the_trace do
    counted =
      Ast.disj([
        Ast.conj([Ast.eq(Ast.x(), 1), Ast.eq(Ast.cell(1), 0)]),
        Ast.eq(Ast.cell(1), Ast.add(Ast.at(1, :x, 1, -1), 1))
      ])

    {:ok, uair} = Uair.emit(counted, Interpretation.new([[0, 1, 2, 3, 4]]))
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)

    # Counting from 96 at x = 1 would read 95 off the padding.
    [_count | rest] = uair.columns
    forged = %{uair | columns: [Enum.to_list(100..93//-1) | rest]}
    assert {:error, {:verifier_rejected, _}} = Prover.prove_uair(forged)
    uair
  end

  @doc "A bare affine read stays tied to the address it names."
  @spec bare_affine_read_keeps_its_address() :: Uair.t()
  example bare_affine_read_keeps_its_address do
    pred = Ast.eq(Ast.at(1, :x, -1, 5), 7)
    {:ok, uair} = Uair.emit(pred, Interpretation.new([[7, 7, 7, 7]]), [{"opened", 1, 2}])
    cube = Integer.pow(2, Uair.num_vars(uair))
    source = [0, 0, 0 | List.duplicate(7, cube - 3)]
    ones = List.duplicate(1, cube)
    zeros = List.duplicate(0, cube)
    sevens = List.duplicate(7, cube)

    [%{value_row: value, row: pointer, bit_rows: [bit0, bit1, bit2], result_row: result}] =
      uair.mode.reads

    [{^pointer, _own}, {slack, _also_own}] = uair.limbs
    one = [pointer, bit0, bit1]
    zero = [bit2, slack]

    columns =
      for {cells, column} <- Enum.with_index(uair.columns) do
        cond do
          column in [0, value] -> source
          column in one -> ones
          column in zero -> zeros
          column == result -> sevens
          true -> cells
        end
      end

    forged = %{uair | columns: columns}

    refute Semantics.valid?(pred, Interpretation.new([[7, 0, 0, 0]]))
    refute Uair.holds?(forged)
    assert {:error, {:verifier_rejected, _}} = Prover.prove_uair(forged)
    uair
  end

  @doc """
  A box commits to the bytes of its rule, so what they list stands in an order of the rule's own.
  Forty reads at fixed columns are tied in the order of the cells they name, on every run.
  """
  @spec ties_stand_in_order() :: Uair.t()
  example ties_stand_in_order do
    reads = for x <- 1..40, do: Ast.at(1, :x, 0, x)
    pred = Ast.eq(Ast.cell(2), Enum.reduce(reads, &Ast.add(&2, &1)))

    {:ok, uair} =
      Uair.emit(pred, Interpretation.new([Enum.to_list(1..40), List.duplicate(820, 40)]))

    assert Enum.map(uair.point_ties, & &1.row) == Enum.to_list(39..0//-1)
    uair
  end

  @doc "A full trace reserves padding: the backend's exempt final row is never an actual cell."
  @spec the_exempt_row_is_padding() :: Uair.t()
  example the_exempt_row_is_padding do
    {:ok, uair} = Uair.emit(Ast.eq(Ast.cell(1), 2), Interpretation.new([List.duplicate(2, 8)]))
    assert Uair.num_vars(uair) == 4
    assert [column] = uair.columns
    assert length(column) == 16
    actual = %{uair | columns: [List.replace_at(column, 7, 3)]}
    padding = %{uair | columns: [List.replace_at(column, 15, 3)]}
    assert {:error, {:verifier_rejected, _}} = Prover.prove_uair(actual)
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(padding)
    uair
  end

  @doc """
  I am the trace the forgery starts from: 13 modulo 7919, with explicit quotient
  and slack cells. This isolates range checks from recursive pointer obligations.
  """
  @spec slacked_trace() :: Uair.t()
  example slacked_trace do
    pred =
      Ast.conj([
        Ast.eq(13, Ast.add(Ast.mul(7919, Ast.cell(2)), Ast.cell(1))),
        Ast.eq(Ast.add(Ast.cell(1), Ast.cell(3)), 7918)
        | Enum.map(1..3, &Ast.natural(Ast.cell(&1)))
      ])

    {:ok, uair} = Uair.emit(pred, Interpretation.new([[13], [0], [7905]]))
    # The three cells, and after them a limb for the remainder, which 13 bounds, eight for the
    # quotient and two for the slack.
    assert Uair.word_lookups(uair) == for(column <- 3..13, do: {column, 8})
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, name: :slacked_trace)
    uair
  end

  @doc """
  I am the pair of verdicts the range declarations decide between. A remainder above
  its modulus keeps `e = m*q + r` true when the quotient falls by one, so the whole
  polynomial program holds of this trace; the slack and the quotient go negative for
  it, and the door carries them to the backend as built. Each moved cell carries its low
  limb, so every spelling holds too. Declared, the Word tables refuse the limbs. With no
  limb declared, the same trace proves a remainder of 7932 out of a modulus of 7919.
  """
  @spec forged_remainder_verdicts() :: {Refusal.t(), Prover.Report.t()}
  example forged_remainder_verdicts do
    uair = slacked_trace()
    modulus = 7919

    columns =
      for {cell, low, by} <- [{0, 3, modulus}, {1, 4, -1}, {2, 12, -modulus}],
          column <- [cell, low],
          reduce: uair.columns do
        columns -> List.update_at(columns, column, &List.update_at(&1, 0, fn v -> v + by end))
      end

    forged = %{uair | columns: columns}
    assert Enum.at(Enum.at(columns, 0), uair.len - 1) >= modulus
    dropped = %{forged | limbs: []}

    assert {:error, {:prover_failed, %{said: said}} = refused} =
             Prover.prove_uair(forged, name: :forged_remainder, unchecked: true)

    assert said =~ "Lookup"

    assert {:ok, %Prover.Report{} = proved, _id} =
             Prover.prove_uair(dropped, name: :dropped_remainder, unchecked: true)

    {refused, proved}
  end

  @doc """
  I am the standing audit of the range declarations. Only Word tables over the limbs that spell
  a natural discharge it, so one whose number no declared limbs spell is an obligation the proof
  has stopped carrying. A declaration on a claim would discharge nothing, the lookup argument
  ranging over the witness trace and a claim riding outside it. Both counts stand at zero, over
  one statement of every shape the corpus writes. The composed pointers are declared as well.
  """
  @spec declarations([{atom(), Statement.t()}]) ::
          [{atom(), non_neg_integer(), non_neg_integer()}]
  example declarations(corpus \\ EForgery.statements()) do
    for {name, statement} <- corpus do
      {pred, witness} = {Statement.pred(statement), Statement.witness(statement)}
      {:ok, uair} = Uair.emit(pred, witness, Statement.claims(statement))
      declared = Uair.word_lookups(uair)
      spelled = spelled(uair)
      obliged = naturals(pred)

      lost =
        for term <- obliged,
            numbers = Enum.map(uair.len..1//-1, &natural(Semantics.eval(term, witness, &1))),
            numbers not in spelled,
            do: term

      assert lost == [], "#{name} obliges #{inspect(lost)} and declares nothing that spells it"
      claimed = for {column, _width} <- declared, column < uair.num_public, do: column
      assert claimed == [], "#{name} declares over a claim"
      {name, length(obliged), length(declared)}
    end
  end

  @spec out_of_range_claim_is_refused() :: Refusal.t()
  example out_of_range_claim_is_refused do
    {:error, reason} =
      Prover.prove(Statement.pred(EUser.fibonacci()), Statement.witness(EUser.fibonacci()),
        claims: [{"n", 9, 1}]
      )

    assert {:claim_outside_witness, _} = reason
    reason
  end

  @spec negative_cell_is_refused() :: Refusal.t()
  example negative_cell_is_refused do
    {:ok, uair} =
      Uair.emit(Statement.pred(EUser.fibonacci()), Statement.witness(EUser.fibonacci()))

    negated = %{uair | columns: List.update_at(uair.columns, 0, &List.replace_at(&1, 0, -1))}

    {:error, reason} = ZincPlus.request(negated)
    assert {:witness_value_negative, %{value: -1}} = reason
    reason
  end

  @spec a_forged_presence_is_refused() :: Refusal.t()
  example a_forged_presence_is_refused do
    statement = EUser.power()
    presence = Zkfol.Alloc.presence(Statement.alloc(statement), :power)
    forged = EAst.tamper(Statement.witness(statement), presence, 1, 7)
    {:error, reason} = Prover.prove(Statement.pred(EUser.power()), forged)

    assert {:witness_unsatisfies_schedule, %{column: 1}} = reason
    reason
  end

  @doc "Cells a head spells at named columns are ties: no address, no bits, no Word."
  @spec named_cells_are_tied() :: Uair.t()
  example named_cells_are_tied do
    statement = EUser.open_tail()
    {:ok, uair} = Uair.emit(Statement.pred(statement), Statement.witness(statement))

    assert uair.limbs == []
    assert uair.mode == %Uair.Plain{}
    assert [%{selections: [_one]}] = uair.selected_lookups

    # The one tie holds the bank's presence at its last element.
    assert [%Zkfol.ZincPlus.Tie{}] = uair.point_ties
    assert Uair.num_cols(uair) == 6
    assert length(uair.program) == 107
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, name: :named_cells)
    uair
  end

  @doc """
  I am the spec held to the statement rather than to the witness. What the prover is
  handed, cells apart, is the predicate's and the declared length's together: two
  witnesses of one predicate at one length emit the same shifts, program, lookups,
  ties and reads, and differ only in cells. A witness standing at another length is
  refused, because sizing to it would hand whoever holds the witness the choice of
  which statement was proved.

  Determinism is half the story, and the half that bites is the other one. `hop(5)`
  and `hop(16)` share a spec exactly, so a spec is not what tells them apart: their
  difference is a cell, and a cell is committed, which is to say the prover's. Only
  a claim lifts it into a public column, which the verifier holds in the clear and
  absorbs into the transcript itself. So a box meaning `hop(16)` is answered by the
  spec plus the claim, never by the spec alone.
  """
  @spec spec_belongs_to_the_statement() :: [Uair.t()]
  example spec_belongs_to_the_statement do
    hopped = fn n ->
      {:ok, statement, _trace} =
        Pipeline.run(Pipeline.default(), %Statement{rels: [EAl.hop_rel()], args: [n]})

      {Statement.pred(statement), Statement.witness(statement)}
    end

    {pred, five} = hopped.(5)
    {again, sixteen} = hopped.(16)

    assert again == pred
    assert Interpretation.len(five) == 2 and Interpretation.len(sixteen) == 2

    {:ok, a} = Uair.emit(pred, five, [], 2)
    {:ok, b} = Uair.emit(pred, sixteen, [], 2)

    assert spec(a) == spec(b)
    assert a.columns != b.columns

    assert {:error, {:witness_length_not_declared, %{declared: 3, witness: 2}}} =
             Uair.emit(pred, five, [], 3)

    # One spec, two statements: what tells them apart has to be a claim, or nothing
    # a verifier holds does. Claimed, `n` heads a public column read in the clear.
    {:ok, claimed_five} = Uair.emit(pred, five, [{"n", 1, 2}], 2)
    {:ok, claimed_sixteen} = Uair.emit(pred, sixteen, [{"n", 1, 2}], 2)

    assert spec(claimed_five) == spec(claimed_sixteen)
    assert claimed_five.num_public == 1
    assert Uair.claimed(claimed_five) == {:ok, [{"n", 5}]}
    assert Uair.claimed(claimed_sixteen) == {:ok, [{"n", 16}]}
    assert hd(claimed_five.columns) == [5 | List.duplicate(1, 7)]
    assert hd(claimed_sixteen.columns) == [16 | List.duplicate(1, 7)]

    [claimed_five, claimed_sixteen]
  end

  @doc """
  I am the statement a box is locked to: the spec and the public columns as one byte
  string, and the 32 bytes it earns.

  A box is 32 bytes and everything else about a spend is the spender's, so the 32 bytes
  have to pin the whole statement. Held to a declared length the spec no longer moves
  under the witness, which stops a spender choosing the circuit; it does not stop them
  choosing the claim. Unclaimed, `hop(5)` and `hop(16)` write the same bytes and earn the
  same commitment, so one box opens for both, and that is the hole rather than the fix.
  Claimed, `n` heads a public column, the bytes part, and the commitments part with them.
  """
  @spec statement_pins_the_claim() :: %{binary() => binary()}
  example statement_pins_the_claim do
    hopped = fn n ->
      {:ok, statement, _trace} =
        Pipeline.run(Pipeline.default(), %Statement{rels: [EAl.hop_rel()], args: [n]})

      {Statement.pred(statement), Statement.witness(statement)}
    end

    {pred, five} = hopped.(5)
    {_again, sixteen} = hopped.(16)

    written = fn witness, claims ->
      {:ok, uair} = Uair.emit(pred, witness, claims, 2)
      {:ok, bytes} = Wire.encode(uair)
      bytes
    end

    bare_five = written.(five, [])
    bare_sixteen = written.(sixteen, [])
    claimed_five = written.(five, [{"n", 1, 2}])
    claimed_sixteen = written.(sixteen, [{"n", 1, 2}])

    assert <<"ZKFS", 2, _rest::binary>> = bare_five
    assert written.(five, []) == bare_five

    # Unclaimed the two statements are one statement, which is the thing to see.
    assert bare_five == bare_sixteen
    assert Wire.digest(bare_five) == Wire.digest(bare_sixteen)

    # Claimed they are two, and the claim is the only reason.
    assert claimed_five != claimed_sixteen
    assert Wire.digest(claimed_five) != Wire.digest(claimed_sixteen)

    # A claim costs the column it publishes and nothing more: eight cells of eight
    # bytes. On zkFOL 0.5.0 it cost more, because the row it named was handed to a
    # twin with bonds tying the two. The column count is now the same claimed or not.
    assert byte_size(claimed_five) - byte_size(bare_five) == 8 * 2 ** 3

    Map.new([bare_five, claimed_five, claimed_sixteen], &{Wire.digest(&1), &1})
  end

  @doc """
  I am the row list held to the columns it names, at every trace length.

  `rows` says what each committed column stands for and `columns` holds the cells, so
  a reader pairs them by position. They used to be able to disagree: the struct named
  `[:x, :ones]` whenever X was committed, while a one-column trace commits X alone and
  no ones beside it, giving five names for four columns and an off-by-one for anything
  pairing them. `index_pin/5` now says which tags it appended rather than being
  guessed at from elsewhere.
  """
  @spec rows_name_the_columns() :: [{pos_integer(), non_neg_integer()}]
  example rows_name_the_columns do
    for len <- 1..6 do
      # Naming x is what commits the index column, and committing it is what the
      # one-column clause of `index_pin/5` special-cases, so the predicate has to
      # mention x for this to reach the case it is about.
      witness = Interpretation.new([Enum.to_list(1..len)])
      {:ok, uair} = Uair.emit(Ast.eq(Ast.cell(1), Ast.x()), witness, [], len)

      assert length(uair.rows) == Uair.num_cols(uair),
             "len #{len}: #{inspect(uair.rows)} names #{length(uair.rows)} of " <>
               "#{Uair.num_cols(uair)} columns"

      {len, Uair.num_cols(uair)}
    end
  end

  @doc """
  I am a spend as a box is actually opened by one: the commitment it is locked by,
  the statement it claims, and a proof of that statement.

  Everything else here builds a piece. This builds all three from one call, which is
  what someone authoring a contract needs and what nothing offered before. The proof
  is real Zinc+ output, not a stand-in, and `Zkfol.Spend.build/3` verifies it before
  returning it, so a spend that reaches this point has already been checked once by
  the side that made it.

  The commitment is the SHA-256 of the statement, so it is the same 32 bytes the
  node recomputes and compares. Raw, this proof is under the 65535 bytes a spending
  proof field holds, where on zkFOL 0.5.0 it was past them. A vesting proof still is,
  which is why the proposition has a deflated form.
  """
  @spec a_spend_is_three_things() :: Zkfol.Spend.t()
  example a_spend_is_three_things do
    {:ok, statement, _trace} =
      Pipeline.run(Pipeline.default(), %Statement{rels: [EAl.hop_rel()], args: [16]})

    {:ok, spend} =
      Zkfol.Spend.build(Statement.pred(statement), Statement.witness(statement),
        claims: [{"n", 1, 2}],
        len: 2
      )

    assert byte_size(spend.commitment) == 32
    assert spend.commitment == Wire.digest(spend.statement)
    assert <<"ZKFS", 2, _rest::binary>> = spend.statement
    assert spend.claims == [{"n", 16}]

    # The proof is the prover's own bytes, and raw it fits the field.
    assert byte_size(spend.proof) in 1..65535

    hex = Zkfol.Spend.hex(spend)
    assert String.length(hex.commitment) == 64
    assert byte_size(spend.statement) * 2 == String.length(hex.statement)

    spend
  end

  @doc """
  A statement says which cells its proof was made at, and writes only i64. The prover
  takes a trace at the narrowest cells that hold every value of it, the witness's with
  the public ones. `20!` is the last factorial under that width and is proved there;
  `21!` is proved at wider cells, so its statement is refused rather than written beside
  a proof that does not open it. The width ends at `2^62` exactly.
  """
  @spec a_statement_is_written_where_it_is_proved() :: Refusal.t()
  example a_statement_is_written_where_it_is_proved do
    emitted = fn n ->
      {:ok, statement, _trace} =
        Pipeline.run(Pipeline.default(), %Statement{rels: [EFacts.factorial()], args: [n]})

      {:ok, uair} = Uair.emit(Statement.pred(statement), Statement.witness(statement))
      uair
    end

    backend = fn uair ->
      {:ok, %Prover.Report{backend: backend}, _id} = Prover.prove_uair(uair)
      backend
    end

    [narrow, wide] = Enum.map([20, 21], emitted)

    assert {:ok, <<"ZKFS", 2, _rest::binary>>} = Wire.encode(narrow)
    assert backend.(narrow) == ZincPlus.pcs_params().backend

    assert backend.(wide) == ZincPlus.pcs_params().backend <> "/int768"
    assert {:error, reason} = Wire.encode(wide)
    assert {:value_exceeds_statement, %{value: 51_090_942_171_709_440_000}} = reason

    edge = fn value ->
      %{narrow | columns: List.update_at(narrow.columns, 0, &List.replace_at(&1, 0, value))}
    end

    assert {:ok, _bytes} = Wire.encode(edge.(Integer.pow(2, 62) - 1))
    assert {:error, {:value_exceeds_statement, _}} = Wire.encode(edge.(Integer.pow(2, 62)))
    reason
  end

  # Everything of an emission that crosses to the prover, cells apart: the shape a
  # verifier is handed. `len` is not among it, so it is not compared here.
  @spec spec(Uair.t()) :: map()
  defp spec(uair) do
    uair
    |> Map.take([
      :num_public,
      :shifts,
      :program,
      :limbs,
      :selected_lookups,
      :point_ties,
      :mode
    ])
    |> Map.merge(%{num_cols: Uair.num_cols(uair), num_vars: Uair.num_vars(uair)})
  end

  # A term owes its limbs nothing where it is no natural, and they are laid as 0 there.
  @spec natural(integer() | :error) :: non_neg_integer()
  defp natural(value) when is_integer(value) and value >= 0, do: value
  defp natural(_value), do: 0

  # Every number that limbs declared side by side spell, by its cells over the trace.
  @spec spelled(Uair.t()) :: MapSet.t([non_neg_integer()])
  defp spelled(uair) do
    limbs =
      for {column, width} <- Uair.word_lookups(uair),
          do: {uair.columns |> Enum.at(column) |> Enum.take(uair.len), width}

    for start <- 0..length(limbs), many <- 1..8, into: MapSet.new() do
      limbs
      |> Enum.slice(start, many)
      |> Enum.reverse()
      |> Enum.reduce(List.duplicate(0, uair.len), fn {cells, width}, higher ->
        Enum.zip_with(cells, higher, &(&1 + (&2 <<< width)))
      end)
    end
  end

  # Every term the predicate obliges as a natural, each once.
  @spec naturals(Ast.pred()) :: [Ast.term_t()]
  defp naturals(pred) do
    pred
    |> Ast.reduce([], fn
      {:natural, term}, terms -> [term | terms]
      _node, terms -> terms
    end)
    |> Enum.uniq()
  end

  @doc """
  A natural has the bits of a cell a statement may hold, so any two such cells compare. The
  largest proves on Zinc+ and over a field, and one more is refused by its value before
  anything is proved. A longer trace is spelled in fewer and wider limbs, and from 512 columns
  on a natural of Zinc+ has fewer bits, near the most that its code then has room for.
  """
  @spec a_natural_has_the_bits_of_a_cell() :: [Refusal.t()]
  example a_natural_has_the_bits_of_a_cell do
    emitted = fn value, len, shape ->
      witness = Interpretation.new([List.duplicate(value, len)])
      Uair.emit(Ast.conj([Ast.natural(Ast.cell(1))]), witness, [], nil, shape)
    end

    # At 300 columns Zinc+'s code has no room for all 62 bits in every cell of one.
    for {len, bits, widths} <- [
          {1, 62, List.duplicate(8, 8)},
          {300, 56, List.duplicate(9, 7)},
          {1_000, 55, List.duplicate(11, 5)},
          {3_000, 52, List.duplicate(13, 4)}
        ] do
      {:ok, summed} = emitted.((1 <<< bits) - 1, len, :summed)
      assert for({_limb, width} <- Uair.word_lookups(summed), do: width) == widths
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(summed)
    end

    {:ok, split} = emitted.((1 <<< 62) - 1, 200, :split)
    assert Uair.word_lookups(split) == [{0, 62}]
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(split, prover: :plonky3)

    for {bits, len, shape} <- [{52, 3_000, :summed}, {62, 1, :summed}, {62, 1, :split}] do
      refusal = {:natural_exceeds_bound, %{value: 1 <<< bits, bits: bits}}
      assert emitted.(1 <<< bits, len, shape) == {:error, refusal}
      refusal
    end
  end

  @doc """
  A constant beside its cells may say the most that a natural can be, as the length of the trace
  does. It has the bits of that then, and so fewer limbs. Else it has those of a cell.
  """
  @spec a_constant_narrows_a_natural() :: [Uair.t()]
  example a_constant_narrows_a_natural do
    cell = Ast.cell(1)

    for {natural, bits} <- [
          {Ast.sub(100, cell), 7},
          {Ast.sub(10_000, Ast.mul(cell, 3)), 14},
          {Ast.sub(:len, cell), 2},
          {Ast.sub(:x, 1), 2},
          {Ast.sub(cell, 1), 62},
          {Ast.mul(Ast.sub(4, cell), Ast.sub(5, cell)), 62}
        ] do
      emitted = fn shape ->
        Uair.emit(
          Ast.conj([Ast.natural(natural)]),
          Interpretation.new([[1, 2, 3]]),
          [],
          nil,
          shape
        )
      end

      {:ok, split} = emitted.(:split)
      assert [{_slack, ^bits}] = Uair.word_lookups(split)

      {:ok, summed} = emitted.(:summed)
      assert length(Uair.word_lookups(summed)) == ceil(bits / 8)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(summed)
      summed
    end
  end

  @doc """
  A clause may say what a cell is at most, as `mod` does of a remainder: by a natural of what it
  leaves of a constant, or by a sum that comes to one. The cell is a natural of no more bits
  there, unless another clause states the same natural and says no such thing.
  """
  @spec a_clause_narrows_a_natural() :: [Uair.t()]
  example a_clause_narrows_a_natural do
    [cell, other] = Enum.map(1..2, &Ast.cell/1)
    below = &Ast.natural(Ast.sub(&1, cell))
    digit = Ast.conj([Ast.natural(cell), below.(999)])
    parts = Ast.eq(Ast.add(Ast.add(cell, 1), other), 1000)

    for {pred, rows, limbs} <- [
          {digit, [[0, 999], [0, 0]], 2 + 2},
          {Ast.conj([Ast.natural(Ast.add(cell, 1)), below.(254)]), [[0, 254], [0, 0]], 1 + 1},
          {Ast.conj([parts, Ast.natural(cell), Ast.natural(other)]), [[0, 999], [999, 0]], 2 + 2},
          {Ast.conj([Ast.eq(Ast.sub(cell, other), 5), Ast.natural(cell)]), [[5, 9], [0, 4]], 8},
          {Ast.disj([digit, Ast.conj([Ast.natural(cell), below.(9)])]), [[0, 999], [0, 0]], 5},
          {Ast.disj([digit, Ast.conj([Ast.natural(cell), Ast.eq(other, 1)])]),
           [[0, 1000], [0, 1]], 8 + 2}
        ] do
      {:ok, uair} = Uair.emit(pred, Interpretation.new(rows))
      assert length(Uair.word_lookups(uair)) == limbs
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)
      uair
    end
  end

  @doc """
  A lookup ranges over every column, so the cells of a selection that a column does not take are
  overwritten with the table. A natural of those cells is cut from what they hold by then. The
  tie beside a clause that says a selection and nothing else has its column as well.
  """
  @spec an_untaken_selection_is_filled_first() :: [Uair.t()]
  example an_untaken_selection_is_filled_first do
    [one, two, three] = Enum.map(1..3, &Ast.cell/1)
    selected = Ast.conj([Ast.eq(one, 1), {:permutes, [two, three], [1, 2]}])
    read = Ast.conj([Ast.eq(one, 2), Ast.natural(two), Ast.natural(Ast.add(two, 1))])
    tied = Ast.eq(Ast.at(1, :x, 0, 2), 9)

    for {pred, rows} <- [
          {Ast.disj([selected, read]), [[1, 2], [2, 5], [1, 7]]},
          {Ast.disj([Ast.conj([{:permutes, [one, two], [1, 2]}]), tied]), [[1, 1, 2], [2, 2, 1]]}
        ],
        {shape, prover} <- [summed: :zinc_plus, split: :plonky3] do
      {:ok, uair} = Uair.emit(pred, Interpretation.new(rows), [], nil, shape)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, prover: prover)
      uair
    end
  end

  @doc """
  From 2^13 columns on a column's number takes two limbs. A pointer is equated to them on the
  cube's last row too, which the program skips, by the row before.
  """
  @spec a_pointer_of_a_long_trace_has_two_limbs() :: Uair.t()
  example a_pointer_of_a_long_trace_has_two_limbs do
    down = Enum.to_list((2 ** 13)..1//-1)
    witness = Interpretation.new([Enum.reverse(down), down, down])
    {:ok, uair} = Uair.emit(Ast.eq(Ast.cell(1, 2), Ast.cell(3)), witness)

    [{_pointer, [{low, 13}, {_high, 13}]}, {_slack, [{_, 13}, {_, 13}]}] = uair.limbs
    before = 2 ** Uair.num_vars(uair) - 2
    assert Enum.all?(Uair.evaluate(uair, before), &(&1 == 0))

    forged = List.update_at(uair.columns, low, &List.update_at(&1, -1, fn limb -> limb + 1 end))
    refute Enum.all?(Uair.evaluate(%{uair | columns: forged}, before), &(&1 == 0))
    uair
  end

  @doc """
  A comparison that fails leaves a slack below zero, and the limbs can spell the number it is
  modulo a power of two past them. Zinc+ holds a spelling over the integers, where the two are
  not the same, for a slack that is a cell of the witness as for one that is an expression.
  """
  @spec a_slack_below_zero_is_not_its_word() :: [Refusal.t()]
  example a_slack_below_zero_is_not_its_word do
    cell =
      Ast.conj([
        Ast.eq(Ast.cell(1), Ast.add(Ast.cell(2), Ast.cell(3))),
        Ast.natural(Ast.cell(3))
      ])

    expression = Ast.conj([Ast.natural(Ast.sub(Ast.cell(1), Ast.cell(2)))])

    for pred <- [cell, expression], len <- [1, 300, 1_100] do
      paid = for cell <- [1000, 900, 100], do: List.duplicate(cell, len)
      {:ok, uair} = Uair.emit(pred, Interpretation.new(paid))
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)

      # A price of 1001 against the 1000 paid.
      cells = for {row, cell} <- [{2, 1001}, {3, -1}], c = column(uair, row), do: {c, cell}
      limbs = for {limb, width} <- Uair.word_lookups(uair), do: {limb, (1 <<< width) - 1}

      forged =
        Enum.reduce(cells ++ limbs, uair.columns, fn {column, cell}, acc ->
          List.update_at(acc, column, fn cells -> List.duplicate(cell, length(cells)) end)
        end)

      assert {:error, {:verifier_rejected, %{said: said}} = refusal} =
               Prover.prove_uair(%{uair | columns: forged}, unchecked: true)

      assert said =~ "AssertZero"
      refusal
    end
  end

  @doc """
  A lookup ranges over a column whatever clause a row takes, so a comparison past the bits of a
  natural is laid as 0 where its clause is not taken, and refused by name where it is.
  """
  @spec a_clause_not_taken_bounds_nothing() :: Refusal.t()
  example a_clause_not_taken_bounds_nothing do
    worth = Ast.mul(Ast.cell(2), Ast.cell(3))

    sale =
      Ast.disj([
        Ast.eq(Ast.cell(1), 1),
        Ast.conj([Ast.eq(Ast.cell(1), 0), Ast.natural(Ast.sub(worth, 1000))])
      ])

    [signed, priced] = for by <- [1, 0], do: Interpretation.new([[by], [1 <<< 40], [1 <<< 40]])
    assert Semantics.valid?(sale, signed) and Semantics.valid?(sale, priced)

    # The clause that is taken may read a column back, which the emitter guards.
    counted =
      Ast.disj([
        Ast.conj([Ast.natural(Ast.cell(1)), Ast.natural(Ast.sub(9, Ast.cell(1)))]),
        Ast.eq(Ast.cell(1), Ast.add(Ast.at(1, :x, 1, -1), 1000))
      ])

    for {pred, witness} <- [{sale, signed}, {counted, Interpretation.new([[5, 1005]])}] do
      {:ok, uair} = Uair.emit(pred, witness)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)
    end

    assert {:error, {:natural_exceeds_bound, %{bits: 62}} = refusal} = Uair.emit(sale, priced)
    refusal
  end

  @doc """
  A natural read off a row is bounded where the lookup holds the row, which is inside the trace.
  So a read that nothing else keeps there has a column of its own, equated to it. The forger
  moves the last column past the end, and in the split shape takes the clause that reads there.
  """
  @spec a_natural_is_read_inside_the_trace() :: [Uair.t()]
  example a_natural_is_read_inside_the_trace do
    pointed = Ast.natural(Ast.cell(1, 2))
    ahead = Ast.disj([Ast.eq(Ast.cell(2), 0), Ast.conj([Ast.natural(Ast.at(1, :x, 1, 1))])])

    for {pred, inside, outside} <- [
          {Ast.conj([pointed]), [2, 3, 1], [2, 3, 4]},
          {Ast.conj([Ast.natural(Ast.at(2, :x, 1, 0)), ahead]), [1, 1, 0], [1, 1, 1]}
        ],
        {shape, opts} <- [summed: [unchecked: true], split: [prover: :plonky3]] do
      witness = &Interpretation.new([[5, 6, 7], &1])
      refute Semantics.valid?(pred, witness.(outside))
      {:ok, uair} = Uair.emit(pred, witness.(inside), [], nil, shape)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, opts)

      forged =
        for {cells, row} <- Enum.zip(uair.columns, uair.rows) do
          case row do
            2 -> List.replace_at(cells, 0, List.last(outside))
            {:selector, clause} -> List.replace_at(cells, 0, clause - 1)
            _other -> cells
          end
        end

      assert 2 in uair.rows
      forged = %{uair | columns: forged}
      assert {:error, _refusal} = Prover.prove_uair(forged, opts)
      uair
    end
  end

  @doc """
  A lookup proves that something holds and says no number, so what is proved by one cannot stand
  in a reified predicate, whose number would be the prover's to choose.
  """
  @spec an_obligation_is_not_reified() :: Refusal.t()
  example an_obligation_is_not_reified do
    pred = Ast.eq({:reify, Ast.conj([Ast.natural(Ast.cell(1))])}, Ast.cell(2))

    assert {:error, {:obligation_reified, %{obligation: :natural}} = refusal} =
             Uair.emit(pred, Interpretation.new([[3], [0]]))

    refusal
  end

  @doc """
  A comparison may be with the index, or all that a predicate says. One on a cell may be all that
  a clause says, and what the other clauses read is laid all the same.
  """
  @spec a_natural_stands_alone() :: [Uair.t()]
  example a_natural_stands_alone do
    index = Ast.natural(Ast.sub(:x, Ast.cell(1)))
    ahead = Ast.natural(Ast.add(:x, 7))
    beside = &Ast.disj([Ast.conj([Ast.natural(Ast.cell(1))]), Ast.eq(&1, 9)])
    tie = Ast.at(1, :x, 0, 2)
    pointed = Ast.cell(1, 1)

    for pred <- [index, ahead, beside.(tie), beside.(pointed)], shape <- [:summed, :split] do
      {:ok, uair} = Uair.emit(Ast.conj([pred]), Interpretation.new([[1, 2, 3]]), [], nil, shape)
      assert Uair.holds?(uair)
      prover = if shape == :summed, do: :zinc_plus, else: :plonky3
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, prover: prover)
      uair
    end
  end

  @doc "A tampered limb must be rejected while the value it spells stays unchanged."
  @spec changing_only_a_limb_is_refused() :: Uair.t()
  example changing_only_a_limb_is_refused do
    uair = slacked_trace()
    [{low, 8} | _] = Uair.word_lookups(uair)
    changed = List.update_at(uair.columns, low, &List.replace_at(&1, 0, 14))
    assert uair.columns -- changed == [Enum.at(uair.columns, low)]
    forged = %{uair | columns: changed}
    assert {:error, _reason} = Prover.prove_uair(forged)
    forged
  end

  @doc """
  A limb outside the Word(8) table must be rejected, in the padding too: the table ranges over
  the whole column. Inside it a limb of the last row says nothing, as no column of the trace is
  there.
  """
  @spec a_limb_above_255_is_refused() :: [Uair.t()]
  example a_limb_above_255_is_refused do
    uair = slacked_trace()
    [{low, 8} | _] = Uair.word_lookups(uair)

    changed = fn row, limb ->
      %{uair | columns: List.update_at(uair.columns, low, &List.replace_at(&1, row, limb))}
    end

    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(changed.(-1, 255))

    for row <- [0, -1] do
      forged = changed.(row, 256)
      assert {:error, _reason} = Prover.prove_uair(forged)
      forged
    end
  end

  @spec column(Uair.t(), pos_integer()) :: non_neg_integer() | nil
  defp column(uair, row), do: Enum.find_index(uair.rows, &(&1 == row))
end
