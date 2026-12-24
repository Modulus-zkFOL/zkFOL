defmodule Examples.ESplit do
  @moduledoc "I am the split shape's evidence: it holds where the sum does, and no selector lies."

  use ExExample

  import ExUnit.Assertions

  alias Examples.EDoubling
  alias Examples.EForgery
  alias Examples.EUser
  alias Zkfol.Ast
  alias Zkfol.Face
  alias Zkfol.Interpretation
  alias Zkfol.Lay
  alias Zkfol.Pipeline
  alias Zkfol.Prover
  alias Zkfol.Refusal
  alias Zkfol.Statement
  alias Zkfol.Uair
  alias Zkfol.Uair.Split
  alias Zkfol.Uair.Wire

  @doc """
  Every statement of the corpus holds in both shapes. With nothing claimed, the split one lays
  each column of the sum but the limbs, reads, looks up and ties the same cells, and asks no
  higher degree.
  """
  @spec both_shapes_hold() :: [Uair.t()]
  example both_shapes_hold do
    for {name, statement} <- EForgery.statements() do
      [summed, split] = Enum.map([:summed, :split], &emitted(statement, &1, []))
      assert Uair.holds?(summed) and Uair.holds?(split), "#{name} does not hold"

      limbs = for {limb, _width} <- Uair.word_lookups(summed), do: limb
      laid = Enum.with_index(summed.columns)
      assert for({cells, column} <- laid, column not in limbs, do: cells) -- split.columns == []
      assert named(split) == named(summed)
      assert split.degree <= summed.degree
      split
    end
  end

  @doc """
  The selectors of an inner disjunction sum to the selector of the branch it stands in, so
  they are zero wherever that branch is not taken. The line that says so has the selectors
  beside that branch too and comes to 1, as the outer one does. So a private proof takes a bit
  for each of them, and not as many as a number may have.
  """
  @spec inner_selectors_answer_to_their_branch() :: Uair.t()
  example inner_selectors_answer_to_their_branch do
    inner = Ast.disj([Ast.eq(Ast.cell(2), 5), Ast.eq(Ast.cell(2), 6)])

    pred =
      Ast.disj([
        Ast.conj([Ast.eq(Ast.cell(1), 1), inner]),
        Ast.conj([Ast.eq(Ast.cell(1), 2), Ast.eq(Ast.cell(2), 7)])
      ])

    {:ok, uair} = Uair.emit(pred, Interpretation.new([[1, 1, 2], [5, 6, 7]]), [], nil, :split)
    assert Uair.holds?(uair)

    # A row of the witness or a selector to a line, at x = 3, 2 and 1.
    assert Enum.zip(Face.grid(uair).origins, Enum.map(uair.columns, &Enum.take(&1, 3))) == [
             {"C1", [2, 1, 1]},
             {"C2", [7, 6, 5]},
             {"s1", [0, 1, 1]},
             {"s2", [1, 0, 0]},
             {"s3", [0, 0, 1]},
             {"s4", [0, 1, 0]}
           ]

    refute Uair.holds?(put(uair, 5, 0, 1))

    {lines, _choices} = Split.polynomials(pred)
    [s1, s2, s3, s4] = for k <- 1..4, do: Ast.cell({:selector, k})
    assert Ast.sub(Ast.add(s1, s2), 1) in lines
    assert Ast.sub(Ast.add(Ast.add(s3, s4), s2), 1) in lines
    uair
  end

  @doc """
  Where two branches hold, their selectors share the 1 between them as they like. Where one
  holds it takes the 1 whole, so a selector need not be held to 0 or 1.
  """
  @spec a_selector_need_not_be_a_bit() :: Uair.t()
  example a_selector_need_not_be_a_bit do
    pred = Ast.disj([Ast.eq(Ast.cell(1), 1), Ast.eq(Ast.cell(2), 5)])
    {:ok, uair} = Uair.emit(pred, Interpretation.new([[1, 1], [5, 6]]), [], nil, :split)
    shared = fn row -> uair |> put(2, row, 3) |> put(3, row, -2) end

    # Row 0 is x = 2, where the second branch fails.
    assert Uair.holds?(shared.(1))
    refute Uair.holds?(shared.(0))
    uair
  end

  @doc """
  Every row takes the one clause that derived it. A selector moved to another branch is refused
  by that branch's atoms, and a second set beside the first by their sum.
  """
  @spec a_selector_cannot_lie() :: Uair.t()
  example a_selector_cannot_lie do
    uair = emitted(EUser.registers(), :split)
    assert Uair.holds?(uair)

    for row <- 0..(height(uair) - 2) do
      {[taken], others} = Enum.split_with(selectors(uair), &(at(uair, &1, row) == 1))
      assert length(others) == 2

      for other <- others do
        beside = put(uair, other, row, 1)
        refute Uair.holds?(beside)
        refute Uair.holds?(put(beside, taken, row, 0))
      end
    end

    uair
  end

  @doc """
  Each cell of a trace is moved by one, and the forger lays the selectors again to suit. The
  split shape refuses the cells the sum refuses and no others: all but some of the last row,
  which the program skips, and the slack of a guard on the rows that take the clause without
  one, the base and the padding after it. The sum has that slack in limbs, and the lowest moves.
  """
  @spec a_forged_cell_finds_no_selector() :: [{non_neg_integer(), non_neg_integer()}]
  example a_forged_cell_finds_no_selector do
    [summed, split] = Enum.map([:summed, :split], &emitted(EUser.registers(4), &1))
    last = height(summed) - 1
    [{low, _low} | _] = summed.limbs
    [{slack, _slack}] = split.limbs

    shared =
      for {row, column} <- Enum.with_index(summed.rows), row in split.rows do
        {column, Enum.find_index(split.rows, &(&1 == row))}
      end

    {open, refused} =
      Enum.split_with(for(pair <- [{low, slack} | shared], x <- 0..last, do: {pair, x}), fn
        {{sums, splits}, x} ->
          held = Uair.holds?(put(summed, sums, x, at(summed, sums, x) + 1))
          assert carried?(put(split, splits, x, at(split, splits, x) + 1)) == held
          held
      end)

    assert Enum.all?(open, fn {{_sums, column}, x} ->
             x == last or (column == slack and x >= split.len - 1)
           end)

    for {{_sums, splits}, x} <- refused, do: {splits, x}
  end

  @doc """
  A claim opens the cell it names. In the summed shape it opens the row, which for the sum of a
  list is every partial sum, and so the list; in the split shape the sum stands alone, beside
  the 1 that says the relation holds.
  """
  @spec a_claim_opens_one_cell() :: [Uair.t()]
  example a_claim_opens_one_cell do
    {:ok, solved, _trace} =
      Pipeline.run(
        Pipeline.default(),
        Statement.of(EUser.total(), args: [[3000, 41, 577], :_])
      )

    {:ok, claims} = Lay.claims(Statement.lay(solved), [2])
    [summed, split] = shapes = Enum.map([:summed, :split], &emitted(solved, &1, claims))

    assert [sums, _holds] = Enum.take(summed.columns, summed.num_public)
    assert Enum.reject(sums, &(&1 == 0)) == [3618, 618, 577]

    opened = Enum.take(split.columns, split.num_public)
    assert Enum.map(opened, &Enum.uniq/1) == [[3618], [1]]
    assert Uair.claimed(split) == Uair.claimed(summed)
    shapes
  end

  @doc """
  A prover over a field is handed the statement bytes and the columns they leave out. Between
  them they are the whole trace, because the public columns close the bytes.
  """
  @spec a_field_prover_is_handed_the_trace() :: {binary(), [[integer()]]}
  example a_field_prover_is_handed_the_trace do
    uair = emitted(EDoubling.rewritten_fibonacci_mod(), :split)
    assert uair.num_public == 3

    assert {:ok, {bytes, witness}} = Wire.payload(uair)
    assert Wire.encode(uair) == {:ok, bytes}

    closing = binary_part(bytes, byte_size(bytes), -8 * uair.num_public * height(uair))
    public = Enum.chunk_every(for(<<cell::signed-64 <- closing>>, do: cell), height(uair))
    assert public ++ witness == uair.columns
    {bytes, witness}
  end

  @doc """
  Zinc+ proves the sum, which is what a box commits to and what `Uair.emit/4` writes unasked. A
  prover over a field takes the split shape. Each refuses the other's by name, and where no
  prover is named the shape picks its own.
  """
  @spec each_prover_takes_its_own_shape() :: [Refusal.t()]
  example each_prover_takes_its_own_shape do
    statement = EUser.registers()
    [summed, split] = Enum.map([:summed, :split], &emitted(statement, &1))

    assert Uair.emit(Statement.pred(statement), Statement.witness(statement)) == {:ok, summed}
    assert {:ok, <<_digest::binary-32>>} = Wire.commitment(summed)

    refusal = {:shape_not_taken, %{shape: :split, takes: :summed}}
    assert Prover.prove_uair(split, prover: :zinc_plus) == {:error, refusal}
    assert Prover.prove_uair(split, prover: :zinc_plus, unchecked: true) == {:error, refusal}
    assert Wire.commitment(split) == {:error, refusal}

    assert {:error, {:shape_not_taken, %{shape: :summed, takes: :split}} = other} =
             Prover.prove_uair(summed, prover: :plonky3)

    assert {:ok, %Prover.Report{backend: "zinc-plus-" <> _pin}, _id} = Prover.prove_uair(summed)
    assert {:ok, %Prover.Report{backend: "plonky3-" <> _pin}, _id} = Prover.prove_uair(split)

    [refusal, other]
  end

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  @spec emitted(Statement.t(), Uair.shape()) :: Uair.t()
  defp emitted(statement, shape), do: emitted(statement, shape, Statement.claims(statement))

  @spec emitted(Statement.t(), Uair.shape(), [Interpretation.claim()]) :: Uair.t()
  defp emitted(statement, shape, claims) do
    {:ok, uair} =
      Uair.emit(Statement.pred(statement), Statement.witness(statement), claims, nil, shape)

    uair
  end

  # Whether some branch at every row carries the trace. A selector is read at its own row and
  # no other, so the forger lays them row by row.
  @spec carried?(Uair.t()) :: boolean()
  defp carried?(uair) do
    Enum.all?(0..(height(uair) - 2), fn row ->
      Enum.any?(selectors(uair), fn taken ->
        uair
        |> selectors()
        |> Enum.reduce(uair, &put(&2, &1, row, if(&1 == taken, do: 1, else: 0)))
        |> Uair.evaluate(row)
        |> Enum.all?(&(&1 == 0))
      end)
    end)
  end

  # What the reads, the other lookups and the ties name, each column by its cells.
  @spec named(Uair.t()) :: [term()]
  defp named(uair) do
    cells = &Enum.at(uair.columns, &1)
    reads = if uair.mode == %Uair.Plain{}, do: [], else: uair.mode.reads

    [
      for(r <- reads, do: Enum.map([r.row, r.value_row, r.result_row | r.bit_rows], cells)),
      for(l <- uair.selected_lookups, do: %{l | columns: Enum.map(l.columns, cells)}),
      for(l <- uair.permuted_lookups, do: %{l | columns: Enum.map(l.columns, cells)}),
      for(
        %{target: {:broadcast, c}} = t <- uair.point_ties,
        do: {cells.(t.column), t.row, cells.(c)}
      )
    ]
  end

  @spec selectors(Uair.t()) :: [non_neg_integer()]
  defp selectors(uair),
    do: for({{:selector, _n}, column} <- Enum.with_index(uair.rows), do: column)

  @spec height(Uair.t()) :: pos_integer()
  defp height(uair), do: 2 ** Uair.num_vars(uair)

  @spec at(Uair.t(), non_neg_integer(), non_neg_integer()) :: integer()
  defp at(uair, column, row), do: uair.columns |> Enum.at(column) |> Enum.at(row)

  @spec put(Uair.t(), non_neg_integer(), non_neg_integer(), integer()) :: Uair.t()
  defp put(uair, column, row, cell),
    do: %{uair | columns: List.update_at(uair.columns, column, &List.replace_at(&1, row, cell))}
end
