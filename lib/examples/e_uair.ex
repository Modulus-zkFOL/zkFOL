defmodule Examples.EUair do
  @moduledoc "I am the prover boundary's evidence: what it refuses, and the shapes it emits."

  use ExExample

  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EAst
  alias Examples.EDoubling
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

  @doc "I take the plain route on purpose: the trace's own values need int768."
  @spec big_values_prove(pos_integer()) :: Log.Ran.t()
  example big_values_prove(n \\ 98) do
    route = EUser.plain()
    ran = Zkfol.compile(%Statement{rels: [EFacts.factorial()], args: [n]}, pipeline: route)

    assert %Prover.Report{} = report = Log.report(Log.snapshot(), ran)
    assert report.backend =~ "int768"
    ran
  end

  @doc "I am the pinned code's own parameters, not a copy of them."
  @spec the_code_answers_its_parameters() :: ZincPlus.pcs_params()
  example the_code_answers_its_parameters do
    pcs = ZincPlus.pcs_params()

    assert pcs.rep_factor > 1
    assert pcs.column_openings > 0
    assert pcs.degree > 0
    assert pcs.backend =~ "zinc-plus"
    pcs
  end

  @doc "Pointer bounds keep their degree as the trace grows; forged bounds fail at the prover."
  @spec pointer_bounds_have_fixed_degree() :: Uair.t()
  example pointer_bounds_have_fixed_degree do
    emitted =
      for len <- [8, 65] do
        values = Enum.to_list(1..len)
        pointers = tl(values) ++ [1]
        witness = Interpretation.new([values, pointers, pointers])
        {:ok, uair} = Uair.emit(Ast.eq(Ast.cell(1, 2), Ast.cell(3)), witness)
        assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair)
        uair
      end

    [short, long] = emitted
    assert short.degree == long.degree
    assert long.degree < ZincPlus.pcs_params().degree
    [%{row: pointer, bit_rows: [bit | _]}] = long.mode.reads
    [{^pointer, 32, 8}, {slack, 32, 8}] = long.word_lookups

    for {row, value} <- [{pointer, 0}, {pointer, long.len + 1}, {slack, 2 ** 32}, {bit, 2}] do
      forged = List.update_at(long.columns, row, &List.replace_at(&1, 0, value))
      assert {:error, _refusal} = Prover.prove_uair(%{long | columns: forged})
    end

    # The final cube row is exempt from the polynomial, but still belongs to Word.
    forged = List.update_at(long.columns, slack, &List.replace_at(&1, -1, 2 ** 32))
    assert {:error, {:prover_failed, _}} = Prover.prove_uair(%{long | columns: forged})

    assert {:ok, %Prover.Report{}, _id} =
             Prover.prove_uair(%{long | columns: forged, word_lookups: [{pointer, 32, 8}]})

    long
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

  @spec tampered_is_rejected() :: Refusal.t()
  example tampered_is_rejected do
    {:ok, uair} =
      Uair.emit(Statement.pred(EUser.fibonacci()), Statement.witness(EUser.fibonacci()))

    tampered = %{uair | columns: List.update_at(uair.columns, 1, &List.replace_at(&1, 4, 999))}

    {:error, reason} = Prover.prove_uair(tampered)
    assert {:verifier_rejected, _} = reason
    reason
  end

  @doc """
  I am the trace the forgery starts from: a mod holding its remainder below the
  modulus by a slack cell, six columns laid in a cube of eight.
  """
  @spec slacked_trace() :: Uair.t()
  example slacked_trace do
    statement = EUser.registers_mod(6)
    {:ok, uair} = Uair.emit(Statement.pred(statement), Statement.witness(statement))

    assert {4, 32, 8} in uair.word_lookups
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, name: :slacked_trace)
    uair
  end

  @doc """
  I am the Word lookup made load-bearing. The program runs to the cube's last row and
  stops there, so the slack raised on that row leaves the residue at zero, and raised
  by 2^32 it stays a natural, which the unsigned limbs carry without complaint. The
  declaration on its column is the only refusal left: dropped, this trace proves.
  """
  @spec raised_slack_is_refused() :: Refusal.t()
  example raised_slack_is_refused do
    uair = slacked_trace()
    last = 2 ** Uair.num_vars(uair) - 1
    raise_by = &(&1 + 2 ** 32)

    forged = %{
      uair
      | columns: List.update_at(uair.columns, 4, &List.update_at(&1, last, raise_by))
    }

    assert Enum.all?(List.flatten(forged.columns), &(&1 >= 0))

    assert {:error, {:prover_failed, %{said: said}} = refused} =
             Prover.prove_uair(forged, name: :raised_slack)

    assert said =~ "Lookup"
    refused
  end

  @doc """
  I am the pair of verdicts the range declarations decide between. A remainder above
  its modulus keeps `e = m*q + r` true when the quotient falls by one, so the whole
  polynomial program holds of this trace; the slack and the quotient go negative for
  it, and the door carries them to the backend as built. Declared, the Word tables
  refuse it. Dropped from the two columns the forgery drove below zero, the same
  trace proves a remainder of 7932 out of a modulus of 7919.
  """
  @spec forged_remainder_verdicts() :: {Refusal.t(), Prover.Report.t()}
  example forged_remainder_verdicts do
    uair = slacked_trace()
    modulus = 7919

    at = fn columns, column, move ->
      List.update_at(columns, column, &List.update_at(&1, 0, move))
    end

    columns =
      uair.columns
      |> at.(0, &(&1 + modulus))
      |> at.(2, &(&1 - 1))
      |> at.(4, &(&1 - modulus))

    forged = %{uair | columns: columns}
    assert hd(Enum.at(columns, 0)) >= modulus

    negative =
      for {cells, column} <- Enum.with_index(columns), Enum.any?(cells, &(&1 < 0)), do: column

    dropped = %{forged | word_lookups: Enum.reject(uair.word_lookups, &(elem(&1, 0) in negative))}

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
      declared = for {column, _width, _chunk} <- uair.word_lookups, do: Enum.at(uair.rows, column)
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
    forged = EAst.tamper(Statement.witness(EUser.power()), 4, 4, 7)
    {:error, reason} = Prover.prove(Statement.pred(EUser.power()), forged)

    assert {:witness_unsatisfies_schedule, %{column: 4}} = reason
    reason
  end

  @doc "Cells a head spells at named columns are ties: no address, no bits, no Word."
  @spec named_cells_are_tied() :: Uair.t()
  example named_cells_are_tied do
    statement = EUser.open_tail()
    {:ok, uair} = Uair.emit(Statement.pred(statement), Statement.witness(statement))

    assert uair.word_lookups == []
    assert uair.mode == %Uair.Plain{}
    assert [%{selections: [_one]}] = uair.selected_lookups

    assert uair.point_ties == []
    assert Uair.num_cols(uair) == 5
    assert length(uair.program) == 91
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, name: :named_cells)
    uair
  end

  @doc "The counts are a gate: growth in the translation is a regression, not a drift."
  @spec frozen_shapes() :: [Uair.t()]
  example frozen_shapes do
    doubled = EDoubling.rewritten_fibonacci(100)

    {:ok, kernel} =
      Uair.emit(Statement.pred(doubled), Statement.witness(doubled), Statement.claims(doubled))

    {:ok, generic} =
      Uair.emit(Statement.pred(EUser.fibonacci()), Statement.witness(EUser.fibonacci(12)))

    assert Uair.num_cols(kernel) == 8
    assert Uair.num_cols(generic) == 5
    assert length(kernel.program) == 351
    assert length(generic.program) == 167

    assert generic.shifts == [{0, 1}, {0, 2}, {1, 1}, {1, 2}, {3, 1}, {4, 1}, {4, 5}]
    assert kernel.shifts == [{1, 1}, {2, 1}, {3, 1}, {4, 1}, {6, 1}, {7, 1}, {7, 2}]

    [kernel, generic]
  end

  @doc """
  I am the pointer held to the region its reads reach. The bits spell `len - a` and
  hold the address under the cube, which leaves `a = 0` spellable and aimed at the
  padding no column of the derivation occupies; the region product is the whole lower
  bound. Aimed at 0 with its bits respelled to match, every cell of the trace stays a
  natural and the verifier rejects it; drop the product and the same trace proves.
  """
  @spec aimed_out_of_region_is_rejected() :: Refusal.t()
  example aimed_out_of_region_is_rejected do
    {:ok, statement, _trace} =
      Pipeline.run(Pipeline.default(), %Statement{rels: [EAl.hop_rel()], args: [5]})

    {:ok, uair} = Uair.emit(Statement.pred(statement), Statement.witness(statement))
    assert %Uair.Composed{reads: [%{row: address, bit_rows: [low, high | _rest]} | _]} = uair.mode
    assert uair.len == 2

    at = fn columns, column, value ->
      List.update_at(columns, column, &List.replace_at(&1, 0, value))
    end

    aimed = uair.columns |> at.(address, 0) |> at.(low, 0) |> at.(high, 1)
    assert Enum.all?(List.flatten(aimed), &(&1 >= 0))

    {:error, reason} = Prover.prove_uair(%{uair | columns: aimed}, name: :aimed_out_of_region)
    assert {:verifier_rejected, _said} = reason
    reason
  end

  @doc """
  I am the reach of the program's last-row exemption, measured. The program runs to
  the cube's last row and stops there, and that row is `x = 1` exactly when the trace
  fills its cube. A move of a cell at `x = 1` is held when some column past 1 breaks
  under it and free when none does, and the backend keeps that split exactly: it
  refuses a held move and proves every free one. What the free list holds is how far
  the exemption reaches on that trace, which is nothing at all on some of them.
  """
  @spec last_row_exemption() ::
          [{atom(), [{pos_integer(), integer()}], [{pos_integer(), integer()}]}]
  example last_row_exemption do
    for {name, statement} <- traces(),
        {:ok, uair} <- [Uair.emit(Statement.pred(statement), Statement.witness(statement))],
        2 ** Uair.num_vars(uair) == uair.len do
      witness = Statement.witness(statement)

      moves =
        for row <- 1..Interpretation.arity(witness),
            held = Interpretation.at(witness, row, 1),
            to <- [held + 1, held - 1],
            to >= 0,
            {true, beyond} <- [broken(Statement.pred(statement), witness, row, to)],
            do: {row, to, beyond}

      held = for {row, to, beyond} <- moves, beyond != [], do: {row, to}
      free = for {row, to, beyond} <- moves, beyond == [], do: {row, to}

      assert held != []
      assert {:error, _reason} = forged(uair, hd(held))
      assert Enum.all?(free, &match?({:ok, %Prover.Report{}, _id}, forged(uair, &1)))
      {name, held, free}
    end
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
    assert claimed_five.claims == [{"n", 5}] and claimed_sixteen.claims == [{"n", 16}]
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

    assert <<"ZKFS", 1, _rest::binary>> = bare_five
    assert written.(five, []) == bare_five

    # Unclaimed the two statements are one statement, which is the thing to see.
    assert bare_five == bare_sixteen
    assert Wire.digest(bare_five) == Wire.digest(bare_sixteen)

    # Claimed they are two, and the claim is the only reason.
    assert claimed_five != claimed_sixteen
    assert Wire.digest(claimed_five) != Wire.digest(claimed_sixteen)

    # A claim costs more than the column it publishes: the row it names is touched by
    # the pointer query, so `twinned/4` hands the claim to a twin and the predicate
    # gains the bonds tying them, which the program then carries.
    assert byte_size(claimed_five) - byte_size(bare_five) > 8 * 2 ** 3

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
  node recomputes and compares. Raw, the proof is far past the 65535 byte spending
  proof field, which is why the proposition has a deflated form.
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
    assert <<"ZKFS", 1, _rest::binary>> = spend.statement
    assert spend.claims == [{"n", 16}]

    # The proof is the prover's own bytes, and raw it needs the deflated proposition.
    assert byte_size(spend.proof) > 65535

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

    assert {:ok, <<"ZKFS", 1, _rest::binary>>} = Wire.encode(narrow)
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

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  # The traces the exemption reaches: some filling their cube, one padding.
  @spec traces() :: [{atom(), Statement.t()}]
  defp traces do
    [
      fib: EUser.fibonacci(),
      regs: EUser.registers(),
      mod: EUser.registers_mod(8),
      power: EUser.power()
    ]
  end

  # A move at x = 1: whether the predicate breaks under it at all, and where past x = 1.
  @spec broken(Ast.pred(), Interpretation.t(), pos_integer(), integer()) ::
          {boolean(), [pos_integer()]}
  defp broken(pred, witness, row, to) do
    moved =
      witness
      |> Interpretation.rows()
      |> List.update_at(row - 1, &List.replace_at(&1, 0, to))
      |> Interpretation.new()

    columns = for x <- 1..Interpretation.len(witness), not Semantics.holds?(pred, moved, x), do: x
    {columns != [], columns -- [1]}
  end

  # The same move written into the trace, on the cube's last row, which is x = 1.
  @spec forged(Uair.t(), {pos_integer(), integer()}) ::
          {:ok, Prover.Report.t(), pos_integer()} | {:error, Refusal.t()}
  defp forged(uair, {row, to}) do
    column = Enum.find_index(uair.rows, &(&1 == row))
    last = 2 ** Uair.num_vars(uair) - 1
    columns = List.update_at(uair.columns, column, &List.replace_at(&1, last, to))
    Prover.prove_uair(%{uair | columns: columns}, name: :last_row)
  end

  # Every term the predicate obliges as a natural, each once. One naming a cell names
  # the row its lookup must land on; one over an expression is materialized onto a row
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
end
