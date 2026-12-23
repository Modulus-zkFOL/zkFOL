defmodule Zkfol.Uair do
  @moduledoc """
  I am the UAIR of a statement: its witness as committed columns, and the constraints over
  them. For Zinc+ those are Figure 2's one polynomial, and for a prover over a field one
  constraint per conjunct, with a selector per branch.
  """

  use TypedStruct

  import Bitwise

  alias Zkfol.Ast
  alias Zkfol.Interpretation
  alias Zkfol.Refusal
  alias Zkfol.Semantics
  alias Zkfol.Uair.Composed
  alias Zkfol.Uair.Plain
  alias Zkfol.Uair.Split
  alias Zkfol.ZincPlus

  @typedoc "A UAIR is plain, or is a Section 4 lowering."
  @type mode :: Plain.t() | Composed.t()

  @typedoc """
  How the program states the predicate. `:summed` is Figure 2's one polynomial: what Zinc+
  proves and a box commits to. `:split` is `Zkfol.Uair.Split`'s polynomial per conjunct with a
  selector per branch: what a prover over a field takes.
  """
  @type shape :: :summed | :split

  @typedoc "One composed read: where the address bits live and where the dereference lands."
  @type read :: %{
          row: non_neg_integer(),
          value_row: non_neg_integer(),
          bit_rows: [non_neg_integer()],
          result_row: non_neg_integer()
        }

  @typedoc "A cell of the trace: its row and its column."
  @type cell :: {pos_integer(), pos_integer()}

  @typedoc "A row of the committed columns: a witness row, the index, the ones or a selector."
  @type row :: pos_integer() | :x | :ones | Split.selector()

  @typedoc """
  What a read is to the program: a shift back, a pointer through a row, a tie to a cell
  named by its column, or aimed at an address no shift reaches.
  """
  @type kind ::
          {:shift, non_neg_integer()}
          | :pointer
          | {:tie, cell()}
          | {:aimed, Ast.address()}

  @typedoc """
  One op of the program. `up c` pushes column c at the row; `down i` pushes the column
  of the i-th shift, that shift's rows on; `const` pushes; `add` and `mul` pop two and
  push. What the program leaves on the stack are its roots, each a constraint.
  """
  @type op ::
          {:up, non_neg_integer()}
          | {:down, non_neg_integer()}
          | {:const, integer()}
          | :add
          | :mul

  @typedoc "A column the program reads back, and by how many rows."
  @type shift :: {non_neg_integer(), pos_integer()}

  # A natural has at most the bits of a cell that a statement on the wire may hold.
  @natural_bits 62

  # For Zinc+, the width of a limb beside the bits of a natural. Its table has an entry for every
  # value of a limb, so the longer the trace the wider the limb. The longest traces have a natural
  # of fewer bits, for there its code has room for a cell of only a few bits more.
  @limbs [{8, 62}, {9, 62}, {11, 55}, {13, 52}]

  # The widest cell that Zinc+ has.
  @widest_cell 1 <<< 7040

  typedstruct enforce: true do
    field(:num_public, non_neg_integer())
    # Columns past `len` are padding.
    field(:len, pos_integer())
    field(:claims, [Interpretation.claim()], default: [])
    field(:shifts, [shift()])
    field(:program, [op()])
    field(:degree, non_neg_integer())
    field(:columns, [[integer()]])
    field(:mode, mode(), default: %Plain{})
    field(:shape, shape(), default: :summed)
    field(:rows, [row()], default: [])
    # A bounded column and the Word lookups of its limbs. A column may be its own one limb.
    field(:limbs, [{non_neg_integer(), [ZincPlus.lookup()]}], default: [])
    field(:selected_lookups, [ZincPlus.Selected.t()], default: [])
    field(:permuted_lookups, [ZincPlus.Permuted.t()], default: [])
    field(:point_ties, [ZincPlus.Tie.t()], default: [])
  end

  @doc "I am the Word lookups the limbs owe: one per limb column, over the limb's width."
  @spec word_lookups(t()) :: [ZincPlus.lookup()]
  def word_lookups(%__MODULE__{limbs: limbs}), do: Enum.flat_map(limbs, &elem(&1, 1))

  @doc "I am the committed column count: the columns themselves say it."
  @spec num_cols(t()) :: non_neg_integer()
  def num_cols(%__MODULE__{columns: columns}), do: length(columns)

  @doc "I am the cube’s width: covering `len` plus an exempt padding row, never under three."
  @spec num_vars(t() | pos_integer()) :: pos_integer()
  def num_vars(%__MODULE__{len: len}), do: num_vars(len)
  def num_vars(len) when is_integer(len), do: max(length(Integer.digits(len, 2)), 3)

  @doc "I run the program at one row of the cube: the value of each root, in program order."
  @spec evaluate(t(), non_neg_integer()) :: [integer()]
  def evaluate(uair = %__MODULE__{program: program}, row) do
    program
    |> Enum.reduce([], &step(&1, &2, uair, row))
    |> Enum.reverse()
  end

  @spec step(op(), [integer()], t(), non_neg_integer()) :: [integer()]
  defp step({:const, k}, stack, _, _), do: [k | stack]
  defp step(:add, [b, a | stack], _, _), do: [a + b | stack]
  defp step(:mul, [b, a | stack], _, _), do: [a * b | stack]
  defp step({:up, col}, stack, uair, row), do: [cell(uair, col, row) | stack]

  defp step({:down, i}, stack, uair = %__MODULE__{shifts: shifts}, row) do
    {col, back} = Enum.at(shifts, i)
    [cell(uair, col, row + back) | stack]
  end

  # Past the end of the cube a column reads zero.
  @spec cell(t(), non_neg_integer(), non_neg_integer()) :: integer()
  defp cell(%__MODULE__{columns: columns}, col, row),
    do: columns |> Enum.at(col) |> Enum.at(row, 0)

  @doc "I hold when every root is zero at every row of the cube but the exempt last."
  @spec holds?(t()) :: boolean()
  def holds?(uair = %__MODULE__{}) do
    Enum.all?(0..((1 <<< num_vars(uair)) - 2), fn row ->
      Enum.all?(evaluate(uair, row), &(&1 == 0))
    end)
  end

  @doc "I hold that `uair` states its predicate in the shape its taker proves."
  @spec shaped(t(), shape()) :: :ok | {:error, Refusal.t()}
  def shaped(%__MODULE__{shape: shape}, shape), do: :ok

  def shaped(%__MODULE__{shape: shape}, takes),
    do: {:error, {:shape_not_taken, %{shape: shape, takes: takes}}}

  @doc """
  I translate a statement into what a prover takes: the witness as committed columns with
  the claimed rows first, the program over them, and the lookups. The witness grows a
  row for every term the program cannot read directly.

  `declared` is the trace length the statement stands for. Everything a verifier is
  handed follows from the predicate and that length together: at one length two
  witnesses of a predicate emit the same shifts, program, lookups and ties, and
  differ only in cells. A witness standing at another length is refused rather than
  sized to, because sizing to it hands whoever holds the witness the choice of which
  statement was proved. `nil` takes the witness's own length, which is what a prover
  answering to nobody wants.

  `shape` is how the program states the predicate, summed for Zinc+ and split for a prover
  over a field. The split shape reads the same rows, bounds a wide one whole where the summed
  spells it in limbs, and lays its selectors after every other column. A claim opens its whole
  row in the summed shape, and in the split one no more than the cell it claims, as a column
  that holds nothing else.
  """
  @spec emit(
          Ast.pred(),
          Interpretation.t(),
          [Interpretation.claim()],
          pos_integer() | nil,
          shape()
        ) :: {:ok, t()} | {:error, Refusal.t()}
  def emit(pred, witness, claims \\ [], declared \\ nil, shape \\ :summed) do
    len = Interpretation.len(witness)

    with :ok <- stands(witness, declared),
         :ok <- claimed(claims, witness),
         :ok <- models(pred, witness),
         :ok <- unreified(pred),
         pred = at_branches(pred, &guard(&1, len)),
         # The fill moves cells, so it stands before every row that follows from them.
         {:ok, tables} <- pred |> obligations() |> tables(len),
         {:ok, witness} <- filled(witness, tables, claims),
         {:ok, pred, witness, naturals} <-
           sorted_copies({pred, witness}) |> bounded_expressions(shape),
         obligations = obligations(pred),
         named = Enum.flat_map(obligations, &Ast.reads/1),
         {:ok, pairs} <- pairs(obligations, len),
         {pred, witness, ties} = named_cells(stripped(pred), witness),
         {witness, claims, ties} = told(witness, claims, ties, shape),
         public = for({_name, i, _c} <- claims, uniq: true, do: i),
         pointed = Enum.flat_map(Ast.pointer_derefs(pred), &Tuple.to_list/1),
         {pred, witness, laid_public} = twinned(pred, witness, public, pointed ++ named),
         {:ok, pred, witness, lowering} <- Composed.lower(pred, witness, num_vars(len)),
         # A pointer names a column, or the zero below one.
         pointers = for(row <- lowering.bounded, do: {row, num_vars(len)}),
         bounded = Enum.uniq_by(pointers ++ naturals, &elem(&1, 0)),
         {pred, witness, limbs} = limbed(pred, witness, bounded, shape),
         {polys, choices} = polynomials(pred, len, shape),
         unread =
           named ++
             Enum.flat_map(lowering.reads, &[&1.value_row, &1.result_row]) ++
             Enum.flat_map(ties, fn {i, _c, row} -> [i, row] end),
         rows = layout(polys, laid_public, unread),
         columns = columns(witness, rows),
         {selectors, laid} =
           choices |> Split.selectors(Map.new(Enum.zip(rows, columns)), len) |> Enum.unzip(),
         rows = rows ++ selectors,
         columns = columns ++ laid,
         cols = rows |> Enum.with_index() |> Map.new(),
         shifts = shifts(polys, cols),
         program = Enum.flat_map(polys, &ops(&1, cols, shifts)),
         :ok <- ZincPlus.fits(columns),
         :ok <- within(witness, bounded),
         :ok <- ZincPlus.constants_fit(program) do
      public_rows = Map.new(Enum.zip(public, laid_public))
      claims = for {name, row, x} <- claims, do: {name, Map.fetch!(public_rows, row), x}

      {:ok,
       %__MODULE__{
         num_public: length(laid_public),
         len: len,
         claims: claims,
         shifts: shifts,
         program: program,
         degree: degree(pred, polys, shape),
         columns: columns,
         mode: Composed.emitted(lowering, cols),
         shape: shape,
         rows: rows,
         limbs:
           for {row, limbs} <- limbs do
             {cols[row], for({limb, width} <- limbs, do: {cols[limb], width})}
           end,
         selected_lookups: selected(tables, cols, len),
         permuted_lookups: permuted(pairs, cols, len),
         point_ties:
           for {i, c, row} <- ties do
             %ZincPlus.Tie{column: cols[i], row: len - c, target: {:broadcast, cols[row]}}
           end
       }}
    end
  end

  # A witness of another length answers another statement, so it is refused rather
  # than sized to: the length is the statement's to declare, not the witness's to say.
  @spec stands(Interpretation.t(), pos_integer() | nil) :: :ok | {:error, Refusal.t()}
  defp stands(_witness, nil), do: :ok

  defp stands(witness, declared) do
    case Interpretation.len(witness) do
      ^declared -> :ok
      stood -> {:error, {:witness_length_not_declared, %{declared: declared, witness: stood}}}
    end
  end

  ############################################################
  #                         The rows                         #
  ############################################################

  @doc "I append the rows computed for each leaf and return their witness row numbers."
  @spec rowed(Interpretation.t(), [leaf], (leaf, pos_integer() -> integer())) ::
          {Interpretation.t(), %{leaf => pos_integer()}}
        when leaf: var
  def rowed(witness, leaves, value) do
    columns = 1..Interpretation.len(witness)
    rows = Enum.map(leaves, fn leaf -> Enum.map(columns, &value.(leaf, &1)) end)

    {Interpretation.new(Interpretation.rows(witness) ++ rows),
     Map.new(Enum.with_index(leaves, Interpretation.arity(witness) + 1))}
  end

  # A permuted lookup proves the copy is the same multiset, and a natural between each
  # neighbour proves it is strictly sorted, so the cells are distinct.
  @spec sorted_copies({Ast.pred(), Interpretation.t()}) :: {Ast.pred(), Interpretation.t()}
  defp sorted_copies({pred, witness}) do
    groups = for {:distinct, cells} <- obligations(pred), do: cells

    ranks =
      Enum.flat_map(groups, fn cells -> Enum.map(0..(length(cells) - 1)//1, &{cells, &1}) end)

    {witness, rows} = rowed(witness, ranks, &sorted_value(&1, witness, &2))
    copy = fn cells -> for {^cells, k} <- ranks, do: Ast.cell(rows[{cells, k}]) end

    pred =
      Ast.postwalk(pred, fn
        {:distinct, cells} ->
          Ast.conj([Ast.permuted(cells, copy.(cells)) | ascending(copy.(cells))])

        node ->
          node
      end)

    {pred, witness}
  end

  # Each neighbour exceeds the last by at least one.
  @spec ascending([Ast.term_t()]) :: [Ast.pred()]
  defp ascending(copy) do
    copy
    |> Enum.chunk_every(2, 1, :discard)
    |> Enum.map(fn [a, b] -> Ast.natural(Ast.sub(Ast.sub(b, a), 1)) end)
  end

  # A cell read off the trace leaves the copy at 0; the lookup then fails, as it should.
  @spec sorted_value({[Ast.term_t()], non_neg_integer()}, Interpretation.t(), pos_integer()) ::
          integer()
  defp sorted_value({cells, k}, witness, x) do
    values = Enum.map(cells, &Semantics.eval(&1, witness, x))
    if :error in values, do: 0, else: values |> Enum.sort() |> Enum.at(k)
  end

  # The Word lookup ranges over columns, so a natural is equated to one with the bits of the most
  # it can be, or for Zinc+ to the limbs of one, each a natural itself. The equation stands in
  # the clause that states the natural and binds no other. I return each row a lookup holds
  # beside its bits.
  @spec bounded_expressions({Ast.pred(), Interpretation.t()}, shape()) ::
          {:ok, Ast.pred(), Interpretation.t(), [{pos_integer(), pos_integer()}]}
          | {:error, Refusal.t()}
  defp bounded_expressions({pred, witness}, shape) do
    len = Interpretation.len(witness)
    {width, most} = limb(len, shape)
    bits = bits(pred, len)
    pointers = pred |> stripped() |> Ast.pointer_reads()
    terms = for {:natural, t} <- obligations(pred), do: t

    {held, terms} =
      Enum.split_with(terms, &(shape == :split and inside?(&1, pointers, len)))

    {witness, rows} = rowed(witness, terms, &natural_value(&1, witness, &2))
    slacks = for t <- terms, do: {rows[t], min(bits[t], most)}

    over =
      for {row, bits} <- slacks,
          x <- 1..len,
          value = Interpretation.at(witness, row, x),
          value >= 1 <<< bits,
          do: {row, x, %{value: value, bits: bits}}

    # A column owes nothing to a clause it does not take, so a value over its bits is laid as 0,
    # and refused only where the predicate fails for that.
    witness = Enum.reduce(over, witness, fn {i, x, _}, w -> Interpretation.put(w, i, x, 0) end)
    {witness, limbs} = cut(witness, slacks, width)

    pred =
      Ast.postwalk(pred, fn
        {:natural, t} when is_map_key(rows, t) ->
          naturals = for {limb, _shift} <- limbs[rows[t]], do: Ast.natural(Ast.cell(limb))
          Ast.conj([Ast.eq(spelled(limbs[rows[t]], 0), t) | naturals])

        node ->
          node
      end)

    naturals =
      for(t <- held, do: {elem(Ast.read(t), 0), @natural_bits}) ++
        for {row, bits} <- slacks, {limb, _shift} <- limbs[row], do: {limb, min(bits, width)}

    with :ok <-
           Refusal.refute(
             over,
             fn {_row, x, _detail} -> not guarded?(pred, witness, x) end,
             fn {_row, _x, detail} -> {:natural_exceeds_bound, detail} end
           ),
         do: {:ok, pred, witness, naturals |> Enum.uniq() |> Enum.sort()}
  end

  # Whether a predicate holds once its branches are guarded. `past/2` reads `ones`, which is a
  # row of the cube and of no interpretation.
  @spec guarded?(Ast.pred(), Interpretation.t(), pos_integer()) :: boolean()
  defp guarded?(pred, witness, x) do
    len = Interpretation.len(witness)

    read = fn
      :ones, c -> if c > len - (1 <<< num_vars(len)), do: 1, else: 0
      row, c -> with {:ok, cell} <- Interpretation.fetch(witness, row, c), do: cell
    end

    Semantics.eval(pred, len, x, read) == 0
  end

  # A prover over a field is handed a column whole, and a lookup holds a row at its every column,
  # so there a read that stays in the trace needs no column more. A pointer stays in it where the
  # program reads through it as well.
  @spec inside?(Ast.term_t(), [pos_integer()], pos_integer()) :: boolean()
  defp inside?(term, pointers, len) do
    case Ast.read(term) do
      nil -> false
      {_i, {:at, {:cell, j}, 1, 0}} -> j in pointers
      read -> not match?({:aimed, _address}, kind(read, len))
    end
  end

  # The bits of the most that each natural can be in any clause that states it.
  @spec bits(Ast.pred(), pos_integer()) :: %{Ast.term_t() => pos_integer()}
  defp bits(pred, len) do
    alternatives = for {:disj, branches} <- nodes(pred), branch <- branches, do: branch

    most =
      for clause <- Enum.map([pred | alternatives], &Ast.conjuncts/1),
          ceilings = ceilings(clause, len),
          {:natural, t} <- clause,
          {_least, most} = span(t, len, ceilings),
          do: {t, most |> min((1 <<< @natural_bits) - 1) |> Integer.digits(2) |> length()}

    most
    |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
    |> Map.new(fn {t, bits} -> {t, Enum.max(bits)} end)
  end

  # The most that a clause lets a cell be: a natural may say what it leaves of a constant, and a
  # sum that comes to one says it of each part, as what the others are at least.
  @spec ceilings([Ast.pred()], pos_integer()) :: %{Ast.term_t() => integer()}
  defp ceilings(clause, len) do
    least = fn part -> elem(span(part, len, %{}), 0) end
    left = for {:natural, {:add, {:mul, cell, -1}, k}} when is_integer(k) <- clause, do: {cell, k}

    parts =
      for {:eq, sum, k} when is_integer(k) <- clause,
          parts = summands(sum),
          all = parts |> Enum.map(least) |> Enum.sum(),
          part <- parts,
          do: {part, k - all + least.(part)}

    Enum.reduce(left ++ parts, %{}, fn {cell, k}, most ->
      Map.update(most, cell, k, &min(&1, k))
    end)
  end

  @spec summands(Ast.term_t()) :: [Ast.term_t()]
  defp summands({:add, t, u}), do: summands(t) ++ summands(u)
  defp summands(term), do: [term]

  # The least and the most a term can be, whatever the cells it reads. No cell is negative.
  @spec span(Ast.term_t(), pos_integer(), %{Ast.term_t() => integer()}) :: {integer(), integer()}
  defp span(k, _len, _ceilings) when is_integer(k), do: {k, k}
  defp span(:len, len, _ceilings), do: {len, len}
  defp span(:x, len, _ceilings), do: {1, len}

  defp span({op, t, u}, len, ceilings) when op in [:add, :mul] do
    {{a, b}, {c, d}} = {span(t, len, ceilings), span(u, len, ceilings)}
    Enum.min_max(for m <- [a, b], n <- [c, d], do: if(op == :add, do: m + n, else: m * n))
  end

  defp span(cell, _len, ceilings), do: {0, Map.get(ceilings, cell, @widest_cell)}

  @spec within(Interpretation.t(), [{pos_integer(), pos_integer()}]) ::
          :ok | {:error, Refusal.t()}
  defp within(witness, bounded) do
    cells =
      for {row, bits} <- bounded, x <- 1..Interpretation.len(witness) do
        {Interpretation.at(witness, row, x), bits}
      end

    Refusal.refute(cells, fn {value, bits} -> value >= 1 <<< bits end, fn {value, bits} ->
      {:natural_exceeds_bound, %{value: value, bits: bits}}
    end)
  end

  # A prover over a field cuts a wide row itself. For Zinc+ only a pointer of a trace of 2^13
  # columns or more is wide by now. It is equated to its limbs, and as the program skips the
  # cube's last row, a row back too, which holds it there as well.
  @spec limbed(Ast.pred(), Interpretation.t(), [{pos_integer(), pos_integer()}], shape()) ::
          {Ast.pred(), Interpretation.t(), [{pos_integer(), [{pos_integer(), pos_integer()}]}]}
  defp limbed(pred, witness, bounded, :split),
    do: {pred, witness, for({row, bits} <- bounded, do: {row, [{row, bits}]})}

  defp limbed(pred, witness, bounded, :summed) do
    {width, _most} = limb(Interpretation.len(witness), :summed)
    {witness, limbs} = cut(witness, bounded, width)

    spellings =
      for {row, bits} <- bounded,
          bits > width,
          back <- [0, -1],
          do: Ast.eq(Ast.at(row, :x, 1, back), spelled(limbs[row], back))

    {Ast.conj([pred | spellings]), witness,
     for({row, _bits} <- bounded, do: {row, for({limb, _} <- limbs[row], do: {limb, width})})}
  end

  # The limbs of each bounded row, beside the bit each starts at. A row that one holds is its own.
  @spec cut(Interpretation.t(), [{pos_integer(), pos_integer()}], pos_integer()) ::
          {Interpretation.t(), %{pos_integer() => [{pos_integer(), non_neg_integer()}]}}
  defp cut(witness, bounded, width) do
    leaves =
      for {row, bits} <- bounded, bits > width, shift <- 0..(bits - 1)//width, do: {row, shift}

    {witness, rows} =
      rowed(witness, leaves, fn {row, shift}, x ->
        Interpretation.at(witness, row, x) >>> shift &&& (1 <<< width) - 1
      end)

    wide = Enum.group_by(leaves, &elem(&1, 0), &{rows[&1], elem(&1, 1)})
    {witness, Map.new(bounded, fn {row, _bits} -> {row, Map.get(wide, row, [{row, 0}])} end)}
  end

  # The number that limbs spell, `back` columns away.
  @spec spelled([{pos_integer(), non_neg_integer()}], integer()) :: Ast.ep()
  defp spelled(limbs, back) do
    limbs
    |> Enum.map(fn {limb, shift} -> Ast.mul(Ast.at(limb, :x, 1, back), 1 <<< shift) end)
    |> Enum.reduce(&Ast.add(&2, &1))
  end

  # The width of a limb and the most bits of a natural. A prover over a field cuts a column itself.
  # For Zinc+ the width is the least that a column's number fits, so a pointer is its own limb.
  @spec limb(pos_integer(), shape()) :: {pos_integer(), pos_integer()}
  defp limb(_len, :split), do: {@natural_bits, @natural_bits}

  defp limb(len, :summed),
    do: Enum.find(@limbs, List.last(@limbs), fn {width, _bits} -> width >= num_vars(len) end)

  @spec natural_value(Ast.term_t(), Interpretation.t(), pos_integer()) :: non_neg_integer()
  defp natural_value(term, witness, x) do
    with v when is_integer(v) and v >= 0 <- Semantics.eval(term, witness, x),
         do: v,
         else: (_ -> 0)
  end

  # The program reads only the current column and shifts back. A read at a fixed column
  # becomes a row holding that value, tied to the cell. A read at any other address
  # becomes a pointer row holding the column, equated to the address inside the
  # conjunction that reads it, since on other branches the address may leave the trace.
  @spec named_cells(Ast.pred(), Interpretation.t()) ::
          {Ast.pred(), Interpretation.t(), [{pos_integer(), pos_integer(), pos_integer()}]}
  defp named_cells(pred, witness) do
    len = Interpretation.len(witness)

    leaves =
      reads(pred)
      |> Enum.map(&kind(&1, len))
      |> Enum.filter(&match?({tag, _} when tag in [:tie, :aimed], &1))
      |> Enum.uniq()
      |> Enum.sort()

    {witness, rows} = rowed(witness, leaves, &held(&1, witness, &2, len))
    aimed = for {{:aimed, address}, row} <- rows, into: %{}, do: {row, address}

    pred =
      Ast.postwalk(pred, fn node ->
        with {i, _address} = read <- Ast.read(node),
             leaf when is_map_key(rows, leaf) <- kind(read, len) do
          case leaf do
            {:tie, _cell} -> Ast.cell(rows[leaf])
            {:aimed, _address} -> Ast.cell(i, rows[leaf])
          end
        else
          _in_place -> node
        end
      end)
      |> at_branches(fn branch ->
        pins =
          for {_i, {:at, {:cell, row}, _mul, _add}} <- local_reads(branch),
              is_map_key(aimed, row),
              uniq: true,
              do: Ast.eq(Ast.cell(row), Ast.naming(aimed[row]))

        Ast.conj([branch | pins])
      end)

    # In the order of the leaves: a statement lists its ties, and a map past 32 has no order.
    ties = for {:tie, {i, c}} = leaf <- leaves, do: {i, c, rows[leaf]}
    {pred, witness, ties}
  end

  # A public column is public whole, and a claim is one cell of a row whose others may be the
  # steps to it. So the split shape gives each cell claimed a row that holds it throughout and
  # nothing else, tied to the cell. The summed one opens the row, as a box commits to it.
  @spec told(Interpretation.t(), [Interpretation.claim()], [tie], shape()) ::
          {Interpretation.t(), [Interpretation.claim()], [tie]}
        when tie: {pos_integer(), pos_integer(), pos_integer()}
  defp told(witness, claims, ties, :summed), do: {witness, claims, ties}

  defp told(witness, claims, ties, :split) do
    cells = for {_name, i, c} <- claims, uniq: true, do: {i, c}
    {witness, rows} = rowed(witness, cells, fn {i, c}, _x -> Interpretation.at(witness, i, c) end)

    {witness, for({name, i, c} <- claims, do: {name, rows[{i, c}], c}),
     ties ++ for({i, c} <- cells, do: {i, c, rows[{i, c}]})}
  end

  @spec held(kind(), Interpretation.t(), pos_integer(), pos_integer()) :: integer()
  defp held({:tie, {i, c}}, witness, _x, _len), do: Interpretation.at(witness, i, c)

  # Clamped so the row has a value; the pin then fails for that column, as it should.
  defp held({:aimed, address}, witness, x, len),
    do: address |> Semantics.column(witness, x) |> max(1) |> min(len)

  @spec at_branches(Ast.pred(), (Ast.pred() -> Ast.pred())) :: Ast.pred()
  defp at_branches(pred, fun) do
    pred
    |> Ast.postwalk(fn
      {:disj, branches} -> {:disj, Enum.map(branches, fun)}
      node -> node
    end)
    |> fun.()
  end

  # Alternatives handle their own reads. Inside a term, reify needs the whole value.
  @spec local_reads(Ast.pred()) :: [Ast.read()]
  defp local_reads(branch) do
    for part <- Ast.conjuncts(branch),
        not match?({:disj, _}, part),
        read <- reads(part),
        do: read
  end

  # A branch reading b columns back is undefined at x <= b, where the backend would read
  # the padding, so it holds only where `past/2` says that column is in the trace.
  @spec guard(Ast.pred(), pos_integer()) :: Ast.pred()
  defp guard(branch, len) do
    shifts = for {_i, {:at, :x, 1, add}} <- local_reads(branch), add < 0, do: -add
    b = Enum.max(shifts, fn -> 0 end)

    if b < least(branch),
      do: branch,
      else: Ast.conj(Ast.conjuncts(branch) ++ [Ast.eq(past(b, len), 1)])
  end

  # The least column a branch's own conjuncts let it hold at.
  @spec least(Ast.pred()) :: pos_integer()
  defp least(branch) do
    floors =
      Enum.map(Ast.conjuncts(branch), fn
        {:natural, {:add, :x, k}} when is_integer(k) -> -k
        {:eq, :x, c} when is_integer(c) -> c
        _other -> 1
      end)

    Enum.max([1 | floors])
  end

  # Lookups and pointers range over private columns only, so a claimed row they touch
  # hands its claim to a copy.
  @spec twinned(Ast.pred(), Interpretation.t(), [pos_integer()], [pos_integer()]) ::
          {Ast.pred(), Interpretation.t(), [pos_integer()]}
  defp twinned(pred, witness, public, touched) do
    claimed = Enum.filter(public, &(&1 in touched))
    {witness, twins} = rowed(witness, claimed, &Interpretation.at(witness, &1, &2))
    bonds = for {i, twin} <- Enum.sort(twins), do: Ast.eq(Ast.cell(twin), Ast.cell(i))

    {Ast.conj([pred | bonds]), witness, Enum.map(public, &Map.get(twins, &1, &1))}
  end

  @spec kind(Ast.read(), pos_integer()) :: kind()
  defp kind({_i, {:at, :x, 1, add}}, _len) when add <= 0, do: {:shift, -add}
  defp kind({_i, {:at, {:cell, _j}, 1, 0}}, _len), do: :pointer
  defp kind({i, {:at, _base, 0, c}}, len) when c in 1..len//1, do: {:tie, {i, c}}
  defp kind({_i, address}, _len), do: {:aimed, address}

  @spec nodes(Ast.pred() | Ast.term_t()) :: [Ast.pred() | Ast.term_t()]
  defp nodes(node) do
    node
    |> Ast.reduce([], &[&1 | &2])
    |> Enum.reverse()
  end

  @spec reads(Ast.pred() | Ast.term_t()) :: [Ast.read()]
  defp reads(node) do
    node
    |> nodes()
    |> Enum.map(&Ast.read/1)
    |> Enum.reject(&is_nil/1)
  end

  @spec obligations(Ast.pred()) :: [Ast.pred()]
  defp obligations(pred) do
    pred
    |> nodes()
    |> Enum.filter(&obligation?/1)
    |> Enum.uniq()
  end

  @spec obligation?(Ast.pred()) :: boolean()
  defp obligation?({tag, _t}) when tag in [:natural, :distinct], do: true
  defp obligation?({tag, _cells, _values}) when tag in [:permutes, :permuted], do: true
  defp obligation?(_pred), do: false

  # A reified predicate is the number its equations come to, and no lookup says a number.
  @spec unreified(Ast.pred()) :: :ok | {:error, Refusal.t()}
  defp unreified(pred) do
    reified = for {:reify, phi} <- nodes(pred), obligation <- obligations(phi), do: obligation

    Refusal.refute(reified, fn _obligation -> true end, fn obligation ->
      {:obligation_reified, %{obligation: elem(obligation, 0)}}
    end)
  end

  # Obligations are proved by lookups, not by the polynomial.
  @spec stripped(Ast.pred()) :: Ast.pred()
  defp stripped(pred) do
    Ast.postwalk(pred, fn
      {:conj, parts} -> {:conj, Enum.reject(parts, &obligation?/1)}
      node -> node
    end)
  end

  @spec models(Ast.pred(), Interpretation.t()) :: :ok | {:error, Refusal.t()}
  defp models(pred, witness) do
    Refusal.refute(
      1..Interpretation.len(witness),
      &(not Semantics.holds?(pred, witness, &1)),
      &{:witness_unsatisfies_schedule, %{column: &1}}
    )
  end

  @doc "I read the claims from the public columns."
  @spec claimed(t()) ::
          {:ok, [{String.t(), non_neg_integer()}]} | {:error, Refusal.t()}
  def claimed(%__MODULE__{claims: claims, rows: rows, num_public: num_public} = uair) do
    cols = rows |> Enum.take(num_public) |> Enum.with_index() |> Map.new()
    Refusal.map(claims, &claimed(uair, cols, &1))
  end

  @spec claimed(t(), %{row() => non_neg_integer()}, term()) ::
          {:ok, {String.t(), non_neg_integer()}} | {:error, Refusal.t()}
  defp claimed(
         %__MODULE__{columns: columns, len: len},
         cols,
         {name, row, x}
       )
       when is_binary(name) and is_integer(row) and is_integer(x) and x >= 1 and x <= len do
    with {:ok, column} <- Map.fetch(cols, row),
         {:ok, values} <- Enum.fetch(columns, column),
         {:ok, value} <- Enum.fetch(values, len - x) do
      {:ok, {name, value}}
    else
      _outside -> {:error, {:claim_outside_witness, %{claim: name, row: row, column: x}}}
    end
  end

  defp claimed(_uair, _cols, {name, row, x}),
    do: {:error, {:claim_outside_witness, %{claim: name, row: row, column: x}}}

  defp claimed(_uair, _cols, claim),
    do: {:error, {:claim_outside_witness, %{claim: claim, row: nil, column: nil}}}

  @spec claimed([Interpretation.claim()], Interpretation.t()) ::
          :ok | {:error, Refusal.t()}
  defp claimed(claims, witness) do
    Refusal.refute(
      claims,
      fn {_name, row, x} -> Interpretation.fetch(witness, row, x) == :error end,
      fn {name, row, x} ->
        {:claim_outside_witness, %{claim: name, row: row, column: x}}
      end
    )
  end

  ############################################################
  #                        The lookups                       #
  ############################################################

  @spec tables([Ast.pred()], pos_integer()) ::
          {:ok, [{[integer()], [[cell()]]}]} | {:error, Refusal.t()}
  defp tables(obligations, len) do
    tables = for {:permutes, cells, values} <- obligations, do: {values, cells}

    Refusal.map(tables, fn {values, cells} ->
      with {:ok, selections} <- Refusal.map(1..len, &standing(cells, &1, len)),
           do: {:ok, {values, Enum.uniq(selections)}}
    end)
  end

  @spec pairs([Ast.pred()], pos_integer()) :: {:ok, [[cell()]]} | {:error, Refusal.t()}
  defp pairs(obligations, len) do
    copies = for {:permuted, cells, copy} <- obligations, do: {cells, copy}

    Refusal.flat_map(copies, fn {cells, copy} ->
      Refusal.flat_map(1..len, fn x ->
        with {:ok, first} <- standing(cells, x, len),
             {:ok, second} <- standing(copy, x, len),
             do: {:ok, [first, second]}
      end)
    end)
  end

  # The backend takes a selection as fixed cells, so the address must not depend on the
  # witness and must lie in the trace.
  @spec standing([Ast.term_t()], pos_integer(), pos_integer()) ::
          {:ok, [cell()]} | {:error, Refusal.t()}
  defp standing(cells, x, len) do
    Refusal.map(cells, fn cell ->
      case Ast.read(cell) do
        {i, {:at, :x, mul, add}} when (mul * x + add) in 1..len//1 -> {:ok, {i, mul * x + add}}
        _elsewhere -> {:error, {:selection_outside_trace, %{cell: cell, column: x}}}
      end
    end)
  end

  # The backend checks a selection at every column, inactive branches included, so the
  # cells of an inactive selection are overwritten with the table. A claimed cell may not be.
  @spec filled(Interpretation.t(), [{[integer()], [[cell()]]}], [Interpretation.claim()]) ::
          {:ok, Interpretation.t()} | {:error, Refusal.t()}
  defp filled(witness, tables, claims) do
    held = fn {i, c} -> Interpretation.at(witness, i, c) end

    fills =
      for {values, selections} <- tables,
          cells <- selections,
          Enum.sort(Enum.map(cells, held)) != Enum.sort(values),
          {cell, value} <- Enum.zip(cells, values),
          into: %{},
          do: {cell, value}

    changed = fn {_name, i, c} -> Map.get(fills, {i, c}, held.({i, c})) != held.({i, c}) end

    with :ok <-
           Refusal.refute(claims, changed, fn {name, i, c} ->
             {:selection_changes_claim, %{claim: name, row: i, column: c}}
           end) do
      {:ok,
       Enum.reduce(fills, witness, fn {{i, c}, value}, w -> Interpretation.put(w, i, c, value) end)}
    end
  end

  # One lookup per table, so tables with the same values merge.
  @spec selected([{[integer()], [[cell()]]}], %{row() => non_neg_integer()}, pos_integer()) ::
          [ZincPlus.Selected.t()]
  defp selected(tables, cols, len) do
    groups = Enum.group_by(tables, &elem(&1, 0), &elem(&1, 1))

    for {values, selections} <- Enum.sort(groups) do
      {columns, selections} = slotted(Enum.concat(selections), cols, len)
      %ZincPlus.Selected{columns: columns, values: values, selections: selections}
    end
  end

  @spec permuted([[cell()]], %{row() => non_neg_integer()}, pos_integer()) ::
          [ZincPlus.Permuted.t()]
  defp permuted([], _cols, _len), do: []

  defp permuted(pairs, cols, len) do
    {columns, selections} = slotted(pairs, cols, len)
    pairs = selections |> Enum.chunk_every(2) |> Enum.map(&List.to_tuple/1)
    [%ZincPlus.Permuted{columns: columns, pairs: pairs}]
  end

  # The backend addresses a column by its position in the lookup's sorted column list,
  # and a trace column c as `len - c`.
  @spec slotted([[cell()]], %{row() => non_neg_integer()}, pos_integer()) ::
          {[non_neg_integer()], [[{non_neg_integer(), non_neg_integer()}]]}
  defp slotted(selections, cols, len) do
    columns = for {i, _c} <- Enum.concat(selections), uniq: true, do: cols[i]
    columns = Enum.sort(columns)
    slots = Map.new(Enum.with_index(columns))
    place = fn {i, c} -> {slots[cols[i]], len - c} end
    {columns, Enum.map(selections, &Enum.map(&1, place))}
  end

  ############################################################
  #                        The program                       #
  ############################################################

  # The backend has no column index, so X is a committed column, and the pins are what
  # keep it equal to the index and `ones` equal to 1.
  @spec polynomials(Ast.pred(), pos_integer(), shape()) :: {[Ast.ep()], [Split.choice()]}
  defp polynomials(pred, len, :summed) do
    poly = pred |> Ast.arithmetize() |> indexed(len)

    if pins?(poly),
      do: {[Ast.add(poly, Ast.arithmetize(pinned(len)))], []},
      else: {[poly], []}
  end

  defp polynomials(pred, len, :split) do
    {polys, choices} = Split.polynomials(pred)
    polys = Enum.map(polys, &indexed(&1, len))

    if Enum.any?(polys, &pins?/1),
      do: {polys ++ elem(Split.polynomials(pinned(len)), 0), choices},
      else: {polys, choices}
  end

  @spec indexed(Ast.ep(), pos_integer()) :: Ast.ep()
  defp indexed(poly, len) do
    Ast.postwalk(poly, fn
      :x -> Ast.cell(:x)
      :len -> len
      node -> node
    end)
  end

  @spec pins?(Ast.ep()) :: boolean()
  defp pins?(poly), do: Enum.any?([:x, :ones], &(&1 in Ast.reads(poly)))

  @spec degree(Ast.pred(), [Ast.ep()], shape()) :: non_neg_integer()
  defp degree(pred, _polys, :summed), do: Ast.degree(pred)
  defp degree(_pred, polys, :split), do: polys |> Enum.map(&Ast.degree/1) |> Enum.max()

  # With one column the region is empty, so X is pinned to 1 directly.
  @spec pinned(pos_integer()) :: Ast.pred()
  defp pinned(1), do: Ast.eq(Ast.cell(:x), 1)

  # Where the column before is in the trace X steps by one; elsewhere X is 1.
  defp pinned(len) do
    x = Ast.cell(:x)
    ones = Ast.cell(:ones)
    region = past(1, len)
    stepped = Ast.sub(Ast.sub(x, Ast.at(:x, :x, 1, -1)), 1)

    Ast.conj([
      Ast.eq(ones, 1),
      Ast.eq(ones, Ast.at(:ones, :x, 1, -1)),
      Ast.eq(Ast.mul(region, stepped), 0),
      Ast.eq(Ast.mul(Ast.sub(1, region), Ast.sub(x, 1)), 0)
    ])
  end

  # `ones` is 1 throughout the cube and reads zero past its end, so read far enough back it
  # is 1 exactly where column x - b is in the trace. Past a trace of b columns, it is nowhere.
  @spec past(pos_integer(), pos_integer()) :: Ast.term_t()
  defp past(b, len) when b >= len, do: 0
  defp past(b, len), do: Ast.at(:ones, :x, 1, len - b - (1 <<< num_vars(len)))

  # Claimed rows first, then every row read or named, sorted, then X and ones.
  @spec layout([Ast.ep()], [pos_integer()], [pos_integer()]) :: [row()]
  defp layout(polys, public, unread) do
    reached = Enum.uniq(Enum.map(Enum.flat_map(polys, &reads/1), &elem(&1, 0)) ++ unread)
    witness_rows = reached |> Enum.filter(&is_integer/1) |> Enum.sort()
    public ++ (witness_rows -- public) ++ Enum.filter([:x, :ones], &(&1 in reached))
  end

  # After the passes every read of a polynomial is a column at a shift back.
  @spec shifts([Ast.ep()], %{row() => non_neg_integer()}) :: [shift()]
  defp shifts(polys, cols) do
    polys
    |> Enum.flat_map(&reads/1)
    |> Enum.map(fn {i, {:at, :x, 1, add}} -> {cols[i], -add} end)
    |> Enum.reject(fn {_col, back} -> back == 0 end)
    |> Enum.uniq()
    |> Enum.sort()
  end

  # Bottom up: by the time a node is reached its children are already their ops, so a
  # node's ops are those lists followed by its own op.
  @spec ops(Ast.ep(), %{row() => non_neg_integer()}, [shift()]) :: [op()]
  defp ops(poly, cols, shifts) do
    Ast.postwalk(poly, fn
      k when is_integer(k) ->
        [{:const, k}]

      {:cell, i} ->
        [{:up, cols[i]}]

      {:cell, i, {:at, :x, 1, add}} ->
        [{:down, Enum.find_index(shifts, &(&1 == {cols[i], -add}))}]

      {:add, left, right} ->
        left ++ right ++ [:add]

      {:mul, left, right} ->
        left ++ right ++ [:mul]
    end)
  end

  # A column lists x from `len` down to 1; the padding repeats column 1 so a base branch
  # holds there.
  @spec columns(Interpretation.t(), [row()]) :: [[integer()]]
  defp columns(witness, rows) do
    len = Interpretation.len(witness)
    padding = (1 <<< num_vars(len)) - len

    Enum.map(rows, fn row ->
      values = Enum.map(len..1//-1, &value(witness, row, &1))
      values ++ List.duplicate(List.last(values), padding)
    end)
  end

  @spec value(Interpretation.t(), row(), pos_integer()) :: integer()
  defp value(_witness, :x, x), do: x
  defp value(_witness, :ones, _x), do: 1
  defp value(witness, i, x), do: Interpretation.at(witness, i, x)
end
