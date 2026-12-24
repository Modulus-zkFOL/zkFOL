defmodule Zkfol.Uair.Split do
  @moduledoc """
  I am the split shape: a polynomial per conjunct where Figure 2 sums squares, and a selector
  per branch where it multiplies branches.

  The selectors of a disjunction sum to the one above it, 1 at the top, and each multiplies
  every atom of its branch. The integers and the prime fields have no zero divisors, so where
  the sum is 1 some selector is nonzero, and every atom it multiplies must vanish. So the
  polynomials vanish for some selectors exactly where the atoms of some branch all do. Nothing
  more is asked of a selector, not even that it is 0 or 1, and an atom costs one degree more
  than its own, however many branches stand beside it.

  Below the top the sum has the selectors beside the one above in it too, so that every such
  sum comes to 1. No cell is negative, so a prover that bounds its cells sees by that one sum
  that a bit is enough for each selector in it.

  Over the integers an atom is zero exactly where its equation holds. Over a prime field it is
  zero at every multiple of the prime, so a verifier there has to bound the cells until zero is
  the only multiple an atom can reach.

  ### Public API

  - `polynomials/1` states a predicate, and names the choices its selectors make.
  - `selectors/3` lays the selectors an honest witness has.
  """

  alias Zkfol.Ast
  alias Zkfol.Uair

  @typedoc "A selector's row, numbered in the order the branches are met."
  @type selector :: {:selector, pos_integer()}

  @typedoc """
  One disjunction: the selector above it, 1 at the top, and each branch as its selector and
  the polynomial that is zero where the branch holds.
  """
  @type choice :: {Ast.ep(), [{selector(), Ast.ep()}]}

  @typedoc "The committed columns, each by the row it holds."
  @type columns :: %{Uair.row() => [integer()]}

  @doc "I am `pred` as one polynomial per conjunct, beside its choices, each after the one above."
  @spec polynomials(Ast.pred()) :: {[Ast.ep()], [choice()]}
  def polynomials(pred) do
    {polys, {choices, _selectors}} = stated(pred, 1, [], {[], 0})

    # A predicate the lookups discharge whole still leaves the prover a constraint.
    {if(polys == [], do: [0], else: polys), Enum.reverse(choices)}
  end

  @doc """
  I am each selector beside its cells: where the selector above is 1, the first branch that
  holds takes it. The other columns are read as the backend reads them.
  """
  @spec selectors([choice()], columns(), pos_integer()) :: [{selector(), [integer()]}]
  def selectors([], _columns, _len), do: []

  def selectors([{above, branches} | rest], columns, len) do
    laid = taken(branches, values(above, columns, len), columns, len)
    laid ++ selectors(rest, Map.merge(columns, Map.new(laid)), len)
  end

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  # `above` multiplies every atom: 1 at the top, and below it the selector of the branch. With
  # the selectors `beside` it, and beside those above it, it comes to 1.
  @spec stated(Ast.pred(), Ast.ep(), [Ast.ep()], {[choice()], non_neg_integer()}) ::
          {[Ast.ep()], {[choice()], non_neg_integer()}}
  defp stated({:conj, parts}, above, beside, acc),
    do: Enum.flat_map_reduce(parts, acc, &stated(&1, above, beside, &2))

  # Nothing sums an equation here, so its difference stands without a square.
  defp stated({:eq, t, u}, above, _beside, acc),
    do: {[Ast.mul(above, Ast.sub(Ast.arithmetize(t), Ast.arithmetize(u)))], acc}

  defp stated({:disj, branches}, above, beside, {choices, count}) do
    selected =
      for {branch, j} <- Enum.with_index(branches, 1), do: {{:selector, count + j}, branch}

    choice = {above, for({selector, branch} <- selected, do: {selector, Ast.arithmetize(branch)})}
    selectors = for {selector, _branch} <- selected, do: Ast.cell(selector)
    sum = Enum.reduce(selectors ++ beside, &Ast.add(&2, &1))

    {polys, acc} =
      Enum.flat_map_reduce(
        selected,
        {[choice | choices], count + length(branches)},
        fn {selector, branch}, acc ->
          cell = Ast.cell(selector)
          stated(branch, cell, List.delete(selectors, cell) ++ beside, acc)
        end
      )

    {[Ast.sub(sum, 1) | polys], acc}
  end

  # `left` is what no branch before has taken of the selector above.
  @spec taken([{selector(), Ast.ep()}], [integer()], columns(), pos_integer()) ::
          [{selector(), [integer()]}]
  defp taken([], _left, _columns, _len), do: []

  defp taken([{selector, poly} | rest], left, columns, len) do
    cells = Enum.zip_with(left, values(poly, columns, len), &if(&2 == 0, do: &1, else: 0))
    [{selector, cells} | taken(rest, Enum.zip_with(left, cells, &-/2), columns, len)]
  end

  # A polynomial's value at every row of the cube, where a read past the end is zero.
  @spec values(Ast.ep(), columns(), pos_integer()) :: [integer()]
  defp values(poly, columns, len) do
    constant = &List.duplicate(&1, 2 ** Uair.num_vars(len))

    Ast.postwalk(poly, fn
      k when is_integer(k) -> constant.(k)
      :len -> constant.(len)
      :x -> columns[:x]
      {:cell, row} -> columns[row]
      {:cell, row, {:at, :x, 1, add}} -> Enum.drop(columns[row], -add) ++ List.duplicate(0, -add)
      {:add, a, b} -> Enum.zip_with(a, b, &+/2)
      {:mul, a, b} -> Enum.zip_with(a, b, &*/2)
    end)
  end
end
