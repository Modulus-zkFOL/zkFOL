defmodule Examples.ENames do
  @moduledoc """
  I am random clauses with names of their own and random heads, each read three ways. By its words
  a clause holds where some natural does for each name, and a head where each name is one value.
  The solver looks for them, and the predicate is what a proof shows.
  """

  use ExExample

  import ExUnit.Assertions

  alias Zkfol.Al
  alias Zkfol.Alloc
  alias Zkfol.Ast
  alias Zkfol.Derivation
  alias Zkfol.Interpretation
  alias Zkfol.Lang.Rel
  alias Zkfol.Lay
  alias Zkfol.Phi
  alias Zkfol.Prims
  alias Zkfol.Semantics
  alias Zkfol.Unfold.Bindings

  # The arguments go to 6 and the numbers of a clause to 5, so where some value does for a name
  # there is one that is no more than this.
  @most 100

  @comparisons %{gt: &Prims.gt/0, gte: &Prims.gte/0, lt: &Prims.lt/0, lte: &Prims.lte/0}

  @doc """
  Forty clauses of two parameters, with a name that the solver has to find and one that a sum
  gives, at three points where the words hold and three where they do not. The solver may leave
  a name open, which is no answer, but it does so at fewer points than it answers.
  """
  @spec three_readings_agree() :: [Rel.t()]
  example three_readings_agree do
    :rand.seed(:exsss, 24)
    points = for a <- 0..6, b <- 0..6, do: [a, b]

    asked =
      fn -> {relation(), Enum.shuffle(points)} end
      |> Stream.repeatedly()
      |> Stream.map(fn {relation, points} ->
        {relation, Enum.split_with(points, &words?(relation, &1))}
      end)
      |> Stream.filter(fn {_relation, {held, others}} ->
        length(held) > 2 and length(others) > 2
      end)
      |> Enum.take(40)

    answers =
      for {relation, {held, others}} <- asked,
          {:ok, pred, alloc} = Phi.compile(relation),
          args <- Enum.take(held, 3) ++ Enum.take(others, 3) do
        assert predicate?(relation, args, Alloc.link(pred, alloc), alloc) == args in held

        case Al.derived(relation, args) do
          {:ok, _derivation} -> assert args in held
          {:error, {:no_answer, _}} -> assert args in others
          {:error, {:number_left_open, _}} -> nil
        end
      end

    assert Enum.count(answers) > 2 * Enum.count(answers, &is_nil/1)
    for {relation, _points} <- asked, do: relation
  end

  # What a place of a head is handed: a number, or a list that may have a list in it.
  @places [:number, [:number], [:number, :number], [[:number], :number]]

  @doc """
  A hundred heads of three places. A name that a head has more than once is one value, wherever
  it stands and whichever place comes first: by itself, in a list, or as the rest of one. The
  predicate is read at up to a hundred points, and the solver at one of each kind.
  """
  @spec a_name_is_one_value() :: [Rel.t()]
  example a_name_is_one_value do
    :rand.seed(:exsss, 5)

    asked =
      fn -> for _ <- 1..3, do: Enum.random(@places) end
      |> Stream.repeatedly()
      |> Stream.map(fn places ->
        head = Enum.map(places, &pattern/1)
        points = Enum.uniq(for _ <- 1..100, do: Enum.map(places, &valued/1))
        {places, head, Enum.split_with(points, &(matched(head, &1, %{}) != nil))}
      end)
      |> Stream.filter(fn {_places, _head, {held, others}} -> held != [] and others != [] end)
      |> Enum.take(100)

    for {places, head, {held, others}} <- asked do
      called = %Rel{name: :called, arity: 3, clauses: [{head, []}]}
      handed = Enum.with_index(places, &named/2)
      names = List.flatten(handed)
      call = {:call, :called, Enum.map(handed, &Bindings.bracket/1)}
      caller = %Rel{name: :caller, arity: length(names), clauses: [{names, [call]}]}
      {:ok, pred, alloc} = Phi.compile(caller, [called])
      linked = Alloc.link(pred, alloc)

      for values <- held ++ others do
        fact = {:caller, List.flatten(values)}
        lay = Lay.of(%Derivation{facts: [fact], clauses: [{fact, 0}]}, alloc)
        assert Semantics.valid?(linked, Lay.witness(lay)) == values in held
      end

      for values <- [hd(held), hd(others)] do
        solved = Al.derived([caller, called], List.flatten(values))
        assert match?({:ok, _derivation}, solved) == values in held
      end

      called
    end
  end

  # A pattern for what a place is handed: a name or a number, and a name or an end for a rest.
  defp pattern(:number), do: Enum.random([{:var, :x}, {:var, :y}, 1])
  defp pattern([]), do: Enum.random([{:var, :rest}, nil])

  defp pattern([first | rest]) do
    list = {:cons, pattern(first), pattern(rest)}
    Enum.random([{:var, :rest}, list, list])
  end

  defp named(:number, at), do: {:var, :"a#{at}"}
  defp named(list, at), do: for({t, k} <- Enum.with_index(list), do: named(t, "#{at}#{k}"))

  defp valued(:number), do: Enum.random(0..1)
  defp valued(list), do: Enum.map(list, &valued/1)

  # What the names of a pattern stand for where it takes these values, and nil where it does not.
  defp matched([], [], names), do: names

  defp matched([t | terms], [value | values], names),
    do: with(%{} = names <- matched(t, value, names), do: matched(terms, values, names))

  defp matched({:var, name}, value, names),
    do: if(Map.get(names, name, value) == value, do: Map.put(names, name, value))

  defp matched({:cons, h, t}, [value | rest], names), do: matched([h, t], [value, rest], names)
  defp matched(nil, [], names), do: names
  defp matched(q, q, names), do: names
  defp matched(_term, _value, _names), do: nil

  # `y` is a sum of the others, and two goals speak of all four.
  @spec relation() :: Rel.t()
  defp relation do
    goals = for _ <- 1..2, do: goal([:a, :b, :x, :y])
    body = [{:eq, {:var, :y}, sum([:a, :b, :x])} | goals]
    %Rel{name: :clause, arity: 2, clauses: [{[{:var, :a}, {:var, :b}], body}]}
  end

  defp goal(names) do
    case Enum.random([:eq, :eq, :gt, :gte, :lt, :lte]) do
      :eq -> {:eq, sum(names), sum(names)}
      name -> {:call, @comparisons[name], [sum(names), sum(names)]}
    end
  end

  defp sum(names) do
    [one, other] =
      for _ <- 1..2, do: Ast.mul({:var, Enum.random(names)}, Enum.random([1, 1, -1, 2]))

    Enum.random([one, Ast.add(one, Enum.random(-5..5)), Ast.add(one, other)])
  end

  @spec words?(Rel.t(), [non_neg_integer()]) :: boolean()
  defp words?(relation = %Rel{clauses: [{_head, body}]}, args) do
    Enum.any?(0..@most, fn x ->
      names = names(relation, args, x)
      names.y >= 0 and Enum.all?(body, &holds?(&1, names))
    end)
  end

  defp names(%Rel{clauses: [{_head, [{:eq, _y, sum} | _goals]}]}, [a, b], x) do
    names = %{a: a, b: b, x: x}
    Map.put(names, :y, value(sum, names))
  end

  defp holds?({:eq, t, u}, names), do: value(t, names) == value(u, names)

  defp holds?({:call, ref, [t, u]}, names),
    do: apart(Rel.name(ref), value(t, names), value(u, names)) >= 0

  # What a comparison leaves between its sides, at least 0 where it holds.
  defp apart(:gt, t, u), do: t - u - 1
  defp apart(:gte, t, u), do: t - u
  defp apart(:lt, t, u), do: u - t - 1
  defp apart(:lte, t, u), do: u - t

  defp value({:var, name}, names), do: Map.fetch!(names, name)
  defp value({:add, t, u}, names), do: value(t, names) + value(u, names)
  defp value({:mul, t, u}, names), do: value(t, names) * value(u, names)
  defp value(q, _names), do: q

  # Whether some cells for the names satisfy the predicate. A cell holds no negative number.
  @spec predicate?(Rel.t(), [non_neg_integer()], Ast.pred(), Alloc.t()) :: boolean()
  defp predicate?(relation, args, pred, alloc) do
    Enum.any?(0..@most, fn x ->
      witness = relation |> run(args, names(relation, args, x)) |> Lay.of(alloc) |> Lay.witness()
      cells = witness |> Interpretation.rows() |> List.flatten()
      Enum.all?(cells, &(&1 >= 0)) and Semantics.valid?(pred, witness)
    end)
  end

  # The clause taken with these values for its names, whether it holds or not.
  defp run(%Rel{name: name, clauses: [{_head, body}]}, args, names) do
    root = {name, args}

    compared =
      for {:call, ref, [t, u]} <- body do
        {t, u} = {value(t, names), value(u, names)}
        {{Rel.name(ref), [t, u]}, %{s: apart(Rel.name(ref), t, u)}}
      end

    calls = Enum.map(compared, &elem(&1, 0))

    %Derivation{
      facts: calls ++ [root],
      consumed: [{root, calls}],
      clauses: for(fact <- calls ++ [root], do: {fact, 0}),
      bindings: [{root, names} | compared]
    }
  end
end
