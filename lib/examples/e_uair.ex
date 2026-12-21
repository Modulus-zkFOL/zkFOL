defmodule Examples.EUair do
  @moduledoc "I am the prover boundary's evidence: what it refuses, and the shapes it emits."

  use ExExample
  use Zkfol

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

  @doc "I take the plain route on purpose: the trace's own values need int768."
  @spec big_values_prove(pos_integer()) :: Log.Run.t()
  example big_values_prove(n \\ 98) do
    route = EUser.plain()
    ran = Zkfol.compile(%Statement{rels: [EFacts.factorial()], args: [n]}, pipeline: route)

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
    [{^pointer, _limbs}, {slack, [low | _]}] = long.limbs

    for {row, value} <- [{pointer, 0}, {pointer, long.len + 1}, {slack, 2 ** 32}, {bit, 2}] do
      forged = List.update_at(long.columns, row, &List.replace_at(&1, 0, value))
      assert {:error, _refusal} = Prover.prove_uair(%{long | columns: forged})
    end

    # The final cube row is exempt from the polynomial, but the spelling stated a row back
    # holds it there, so a slack forged past 32 bits must carry its low limb with it.
    forged =
      for {cells, row} <- Enum.with_index(long.columns) do
        case row do
          ^slack ->
            List.replace_at(cells, -1, 2 ** 32)

          ^low ->
            List.update_at(cells, -1, &(&1 + 2 ** 32 - List.last(Enum.at(long.columns, slack))))

          _other ->
            cells
        end
      end

    assert {:error, {:prover_failed, _}} = Prover.prove_uair(%{long | columns: forged})

    # The slack's own equation is stated a row back as well, so even without its limbs'
    # lookups the slack cannot leave its pointer at that row.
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

    [{^pointer, [pointer_low | pointer_high]}, {slack, slack_limbs}] = uair.limbs
    one = [pointer, bit0, bit1, pointer_low]
    zero = [bit2, slack | pointer_high ++ slack_limbs]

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
    assert Enum.map(uair.limbs, &elem(&1, 0)) == [0, 1, 2]
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, name: :slacked_trace)
    uair
  end

  @doc """
  I am the pair of verdicts the range declarations decide between. A remainder above
  its modulus keeps `e = m*q + r` true when the quotient falls by one, so the whole
  polynomial program holds of this trace; the slack and the quotient go negative for
  it, and the door carries them to the backend as built. Each moved cell carries its low
  limb, so every spelling holds too. Declared, the Word tables refuse the limbs.
  Dropped from the three columns the forgery moved, the same trace proves a remainder of
  7932 out of a modulus of 7919.
  """
  @spec forged_remainder_verdicts() :: {Refusal.t(), Prover.Report.t()}
  example forged_remainder_verdicts do
    uair = slacked_trace()
    modulus = 7919

    low = Map.new(uair.limbs, fn {column, [low | _]} -> {column, low} end)

    at = fn columns, column, move ->
      Enum.reduce([column, low[column]], columns, fn c, acc ->
        List.update_at(acc, c, &List.update_at(&1, 0, move))
      end)
    end

    columns =
      uair.columns
      |> at.(0, &(&1 + modulus))
      |> at.(1, &(&1 - 1))
      |> at.(2, &(&1 - modulus))

    forged = %{uair | columns: columns}
    assert Enum.at(Enum.at(columns, 0), uair.len - 1) >= modulus

    dropped = %{forged | limbs: Enum.reject(uair.limbs, &(elem(&1, 0) in [0, 1, 2]))}

    assert {:error, {:prover_failed, %{said: said}} = refused} =
             Prover.prove_uair(forged, name: :forged_remainder, unchecked: true)

    assert said =~ "Lookup"

    assert {:ok, %Prover.Report{} = proved, _id} =
             Prover.prove_uair(dropped, name: :dropped_remainder, unchecked: true)

    {refused, proved}
  end

  @doc """
  I am the standing audit of the range declarations. A naturality names a row and only
  a Word table over that row's column discharges it, so a row that reaches the emission
  undeclared is an obligation the proof has stopped carrying. A claimed row is carried
  by the private copy bonded to it, which holds the same cells; a declaration on the
  claim itself would discharge nothing, the lookup argument ranging over the witness
  trace and a claim riding outside it. Both counts stand at zero, over one statement
  of every shape the corpus writes. Where the declarations outrun the obligations it
  is the composed pointers, whose rows are declared as naturals too.
  """
  @spec declarations([{atom(), Statement.t()}]) ::
          [{atom(), non_neg_integer(), non_neg_integer()}]
  example declarations(corpus \\ EForgery.statements()) do
    for {name, statement} <- corpus do
      pred = Statement.pred(statement)
      {:ok, uair} = Uair.emit(pred, Statement.witness(statement), Statement.claims(statement))

      cells = &Enum.at(uair.columns, Enum.find_index(uair.rows, fn row -> row == &1 end))
      declared = for {column, _limbs} <- uair.limbs, do: Enum.at(uair.rows, column)
      claimed = Enum.take(uair.rows, uair.num_public)
      obliged = naturals(pred)
      carried = MapSet.new(declared, cells)

      lost =
        for {:cell, row} <- obliged,
            row not in declared,
            not (row in claimed and cells.(row) in carried),
            do: row

      assert lost == [], "#{name} obliges #{inspect(lost)} and declares nothing over it"
      assert length(obliged) <= length(declared), "#{name} declares fewer than it obliges"
      assert Enum.filter(declared, &(&1 in claimed)) == [], "#{name} declares over a claim"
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
      :word_lookups,
      :selected_lookups,
      :point_ties,
      :mode
    ])
    |> Map.merge(%{num_cols: Uair.num_cols(uair), num_vars: Uair.num_vars(uair)})
  end

  # Every term the predicate obliges as a natural, each once. One naming a cell names
  # the row its lookup must land on; one over an expression is materialized onto a row
  # of its own, which only the emission knows.
  @spec naturals(Ast.pred()) :: [Ast.term_t()]
  defp naturals(pred) do
    pred
    |> Ast.reduce([], fn
      {:natural, term}, terms -> [term | terms]
      _node, terms -> terms
    end)
    |> Enum.uniq()
  end

  @doc "A tampered limb must be rejected while its parent value stays unchanged."
  @spec changing_only_a_limb_is_refused() :: Uair.t()
  example changing_only_a_limb_is_refused do
    uair = slacked_trace()
    assert [{bounded, [low | _]} | _] = uair.limbs
    original_parent = Enum.at(uair.columns, bounded)
    original_limb = Enum.at(uair.columns, low)

    changed =
      List.update_at(uair.columns, low, fn cells ->
        List.update_at(cells, 0, &rem(&1 + 1, 256))
      end)

    assert changed != uair.columns
    assert Enum.at(changed, bounded) == original_parent
    assert Enum.at(changed, low) != original_limb
    forged = %{uair | columns: changed}
    assert {:error, _reason} = Prover.prove_uair(forged)
    forged
  end

  @doc "A limb outside the Word(8) table must be rejected."
  @spec a_limb_above_255_is_refused() :: Uair.t()
  example a_limb_above_255_is_refused do
    uair = slacked_trace()
    assert [{_bounded, [low | _]} | _] = uair.limbs
    changed = List.update_at(uair.columns, low, &List.replace_at(&1, 0, 256))
    forged = %{uair | columns: changed}
    assert {:error, _reason} = Prover.prove_uair(forged)
    forged
  end

  @doc "A tampered final padded row limb must be rejected."
  @spec a_final_row_limb_tamper_is_refused() :: Uair.t()
  example a_final_row_limb_tamper_is_refused do
    uair = slacked_trace()
    assert [{bounded, [low | _]} | _] = uair.limbs
    last = length(Enum.at(uair.columns, low)) - 1
    original_parent = Enum.at(uair.columns, bounded)

    changed =
      List.update_at(uair.columns, low, fn cells ->
        List.update_at(cells, last, &rem(&1 + 1, 256))
      end)

    assert Enum.at(changed, bounded) == original_parent
    assert Enum.at(changed, low) != Enum.at(uair.columns, low)
    forged = %{uair | columns: changed}
    assert {:error, _reason} = Prover.prove_uair(forged)
    forged
  end
end
