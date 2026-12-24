defmodule Examples.EPhi do
  @moduledoc "I am the lowering's evidence: inlined calls keep their locals, aliases and goal order."

  use ExExample
  use Zkfol

  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EAlloc
  alias Examples.EAst
  alias Examples.EUser
  alias Zkfol.Al
  alias Zkfol.Alloc
  alias Zkfol.Ast
  alias Zkfol.Derivation
  alias Zkfol.Interpretation
  alias Zkfol.Lang.Rel
  alias Zkfol.Lay
  alias Zkfol.Phi
  alias Zkfol.Pipeline
  alias Zkfol.Semantics
  alias Zkfol.Statement
  alias Zkfol.Witness

  defrel local_factor(x) do
    natural(q)
    x = 3 * q
  end

  defrel local_calls(x, y) do
    each([x, y], local_factor())
  end

  defrel ones(0, 0)

  defrel ones(n, c) do
    n = 2 * h + r
    r < 2
    ones(h, d)
    c = d + r
  end

  defrel ones_at_least(n, least) do
    ones(n, c)
    c >= least
  end

  @doc """
  I am a count of the ones in a number. Its last step calls nothing smaller, since 0 is half of 0, so
  a fact could name itself as the one it came from: 0 with a one too many. All the others would stand
  on it, up to 7 with four ones. A fact stands higher than those that it rests on, so none is as high
  as itself, and the matrix is refused whatever heights it has.
  """
  @spec no_fact_rests_on_itself() :: Statement.t()
  example no_fact_rests_on_itself do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [ones_at_least()], args: [7, 3]})

    {pred, lay} = {Statement.pred(statement), Statement.lay(statement)}
    assert Semantics.valid?(pred, Statement.witness(statement))

    step = fn n, c, from ->
      {{:ones, [n, c]}, [{:ones, from}],
       %{n: n, c: c, h: div(n, 2), r: rem(n, 2), d: c - rem(n, 2)}}
    end

    ran = [
      step.(0, 1, [0, 1]),
      step.(1, 2, [0, 1]),
      step.(3, 3, [1, 2]),
      step.(7, 4, [3, 3]),
      {{:ones_at_least, [7, 4]}, [{:ones, [7, 4]}], %{n: 7, least: 4, c: 4}}
    ]

    circular = %Derivation{
      facts: for({fact, _from, _names} <- ran, do: fact),
      consumed: for({fact, from, _names} <- ran, do: {fact, from}),
      clauses:
        for(
          {fact = {name, _}, _from, _names} <- ran,
          do: {fact, if(name == :ones, do: 1, else: 0)}
        ),
      bindings: for({fact, _from, names} <- ran, do: {fact, names})
    }

    forged = circular |> Lay.of(lay.alloc) |> Lay.witness()
    heights = Alloc.row(lay.alloc, {:ones, {:param, :"height'"}})
    columns = 1..Interpretation.len(forged)

    for a <- 0..5, b <- -1..1 do
      raised =
        Enum.reduce(columns, forged, fn x, forged ->
          EAst.tamper(forged, heights, x, a + b * x)
        end)

      refute Semantics.valid?(pred, raised)
    end

    refute Semantics.valid?(pred, forged)
    statement
  end

  defrel total([], sum, sum)

  defrel total(xs, sofar, sum) do
    xs = [x | rest]
    total(rest, sofar + x, sum)
  end

  defrel neighbours(xs) do
    xs = [a, b]
    a + 1 != b
  end

  defrel double(9, 0)
  defrel double(x, y), do: y = 2 * x

  defrel doubled_later(x, z) do
    double(y + 1, z)
    double(x, y)
  end

  @doc """
  I am sums that a clause hands over before the line that says what their parts are: a list that a
  line opens, and a number that a later call gives.
  """
  @spec a_sum_waits_for_its_parts() :: [Statement.t()]
  example a_sum_waits_for_its_parts do
    for {rel, args} <- [
          {total(), [[1, 2], 0, 3]},
          {neighbours(), [[1, 3]]},
          {doubled_later(), [1, 6]}
        ] do
      {:ok, statement, _trace} = Pipeline.run(EUser.plain(), %Statement{rels: [rel], args: args})
      assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
      statement
    end
  end

  defrel paid(_due, 0)

  defrel paid(sum, sum) do
    sum > 1
    sum = 2 * h + r
    r < 2
  end

  @doc """
  I am a name at two places of a head. Each place has a cell of its own and the two are equal by that
  clause, so what is made public of a fact is the fact that was asked for, whichever clause it is by.
  """
  @spec each_place_has_its_cell() :: [Statement.t()]
  example each_place_has_its_cell do
    for args <- [[7, 0], [7, 7]] do
      {:ok, statement, _trace} =
        Pipeline.run(EUser.plain(), %Statement{rels: [paid()], args: args})

      {pred, witness} = {Statement.pred(statement), Statement.witness(statement)}
      assert Semantics.valid?(pred, witness)

      {:ok, opened} = Statement.opened(statement, [1, 2])

      told =
        for {"paid." <> name, row, x} <- Statement.claims(opened),
            do: {name, Interpretation.at(witness, row, x)}

      assert told == Enum.zip(["sum", "a2"], args)
      opened
    end
  end

  defrel repeated_calls(x, y) do
    local_factor(x)
    local_factor(x)
    local_factor(y)
  end

  @doc "A clause-local q is filled from the derivation's bindings."
  @spec factored(pos_integer()) :: Statement.t()
  example factored(x \\ 6) do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [local_factor()], args: [x]})

    assert {{:local_factor, [x]}, %{x: x, q: div(x, 3)}} in Statement.derivation(statement).bindings
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  @spec factored_pair() :: Statement.t()
  example factored_pair do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [local_calls(), local_factor()], args: [6, 9]})

    assert [%Alloc.Member{relation: :local_calls}] = Statement.alloc(statement).members
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  @doc "A goal stated twice is two calls."
  @spec repeated_factors() :: Statement.t()
  example repeated_factors do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{
        rels: [repeated_calls(), local_factor()],
        args: [6, 9]
      })

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel wrapped_calls(n, direct, first, second) do
    EAlloc.held(n, direct)
    n1 = n + 1
    EAlloc.delegated(n1, first)
    EAlloc.delegated(n1, second)
  end

  @doc "The wrapper leaves no member; both of its calls lay from the one fact they consume."
  @spec wrapped() :: Statement.t()
  example wrapped do
    rels = [wrapped_calls(), EAlloc.delegated(), EAlloc.held()]

    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: rels, args: [3, 6, 10, 10]})

    refute Enum.any?(Statement.alloc(statement).members, &(&1.relation == :delegated))
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel division_calls(0, m, x, first, second) do
    mod(x, m, first)
    mod(x + 1, m, second)
  end

  defrel division_calls(1, m, x, first, second) do
    mod(x + 2, m, first)
    mod(x + 3, m, second)
  end

  @doc "The quotients stay local to the calls, and mod needs no member to fill them."
  @spec divided() :: Statement.t()
  example divided do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [division_calls()], args: [1, 5, 17, 4, 0]})

    assert [%Alloc.Member{relation: :division_calls}] = Statement.alloc(statement).members
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel selected_list(0, xs, ys) do
    ys = xs
  end

  defrel selected_list(1, [_head | tail], ys) do
    ys = tail
  end

  defrel selected_head(selector, xs, head) do
    selected_list(selector, xs, ys)
    nth(1, ys, head)
  end

  @doc "Selecting the tail reads its head, not the head of the list handed in."
  @spec selected_second() :: Statement.t()
  example selected_second do
    rels = [selected_head(), selected_list()]

    assert Phi.compile(selected_head(), rels, [0, [10, 20, 30], 10]) ==
             Phi.compile(selected_head(), rels, [1, [10, 20, 30], 20])

    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: rels, args: [1, [10, 20, 30], 20]})

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  @spec aliased() :: Statement.t()
  example aliased do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [EAl.variable_alias()], args: [7, :_]})

    assert Derivation.root(Statement.derivation(statement), :variable_alias) ==
             {:variable_alias, [7, 7]}

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel record_pair([_first, _second])

  defrel selected_record(1, [row], first, second) do
    first = second
    second = row
  end

  defrel selected_record(n, [row, next | tail], first, second) do
    n > 1
    n1 = n - 1
    selected_record(n1, [next | tail], _first, _second)
    first = second
    second = next
    record_pair(row)
    record_pair(next)
  end

  @doc "An output aliased before its record's width is known still opens the record's values."
  @spec selected_records() :: Lay.t()
  example selected_records do
    rels = [selected_record(), record_pair()]
    records = [[10, 11], [20, 21]]
    {:ok, pred, alloc} = Phi.compile(selected_record(), rels, [2, :_, :_, :_])
    {:ok, derivation} = Al.derived(rels, [2, records, :_, :_])
    lay = Lay.of(derivation, alloc)
    witness = Lay.witness(lay)
    assert Semantics.valid?(Alloc.link(pred, alloc), witness)

    for parameter <- [3, 4] do
      {:ok, claims} = Lay.claims(lay, [parameter])

      assert for(
               {name, row, column} <- claims,
               String.ends_with?(name, ".value"),
               do: Interpretation.at(witness, row, column)
             ) == List.last(records)
    end

    lay
  end

  @doc "I write output = middle * 2 before the equation that establishes middle."
  @spec equations() :: Rel.t()
  example equations do
    %Rel{
      name: :afterward,
      arity: 2,
      clauses: [
        {[{:var, :input}, {:var, :output}],
         [
           {:eq, {:var, :output}, {:mul, {:var, :middle}, 2}},
           {:eq, {:var, :middle}, {:add, {:var, :input}, 1}}
         ]}
      ]
    }
  end

  @doc "I derive and lay the same answer in either goal order, on the same predicate and allocation."
  @spec scheduled_equations() :: Statement.t()
  example scheduled_equations do
    relation = equations()
    [{head, goals}] = relation.clauses
    reversed = %{relation | clauses: [{head, Enum.reverse(goals)}]}
    assert {:ok, predicate, allocation} = Phi.compile(relation)
    assert Phi.compile(reversed) == {:ok, predicate, allocation}
    pipeline = %Pipeline{passes: [{Witness, []}, {Phi, []}]}

    statements =
      for relation <- [relation, reversed] do
        {:ok, statement, _trace} = Pipeline.run(pipeline, Statement.of(relation, args: [3, :_]))

        assert Zkfol.Derivation.root(Statement.derivation(statement), :afterward) ==
                 {:afterward, [3, 8]}

        assert Zkfol.Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
        statement
      end

    hd(statements)
  end

  defrel half(whole, kept) do
    kept >= whole - kept
  end

  defrel bit(b) do
    b * b = b
  end

  defrel shares(whole, one, other) do
    whole = one + other
    one = whole - other
  end

  defrel endless(x) do
    xs = [x | ys]
    ys = [x | xs]
  end

  defrel called(f, x), do: f.(x)

  defrel called_by_itself(x) do
    f = called(f)
    f.(x)
  end

  @doc """
  A number may stand on both sides of an equation, and two names may each be said by the other.
  Such an equation is a constraint like any other, and the solver and the predicate hold it at
  the same numbers.
  """
  @spec names_on_both_sides() :: [Zkfol.Ast.pred()]
  example names_on_both_sides do
    for {relation, held, others} <- [
          {half(), [[7, 4], [7, 7], [0, 0]], [[7, 3], [1, 0]]},
          {bit(), [[0], [1]], [[2], [7]]},
          {shares(), [[10, 3, 7], [0, 0, 0]], [[10, 3, 6], [3, 10, 7]]}
        ] do
      {:ok, pred, alloc} = lowered(relation)
      linked = Alloc.link(pred, alloc)

      for args <- held ++ others do
        fact = {relation.name, args}
        lay = Lay.of(%Derivation{facts: [fact], clauses: [{fact, 0}]}, alloc)
        assert Semantics.valid?(linked, Lay.witness(lay)) == args in held
        assert match?({:ok, _derivation}, Al.derived(relation, args)) == args in held
      end

      linked
    end
  end

  @doc "No list and no passed relation holds itself, so a clause that says so never holds."
  @spec nothing_holds_itself() :: [Zkfol.Refusal.t()]
  example nothing_holds_itself do
    assert {:ok, pred, _alloc} = lowered(endless())
    assert {:conj, [{:disj, [_absent]}]} = pred
    assert {:error, {:unbound_variable, _goals}} = lowered(called_by_itself())

    for relation <- [endless(), called_by_itself()] do
      assert {:error, {:no_answer, _relation} = refusal} = Al.derived(relation, [7])
      refusal
    end
  end

  # A lowering that does not end takes all the memory there is, so it runs with a heap of its own.
  @spec lowered(Rel.t()) :: {:ok, Zkfol.Ast.pred(), Alloc.t()} | {:error, Zkfol.Refusal.t()}
  defp lowered(relation) do
    {pid, ref} =
      spawn_monitor(fn ->
        Process.flag(:max_heap_size, %{size: 20_000_000, kill: true, error_logger: false})
        exit({:lowered, Phi.compile(relation)})
      end)

    assert_receive {:DOWN, ^ref, :process, ^pid, {:lowered, answer}}, 30_000
    answer
  end

  defrel ordered_values(x, y) do
    y = x + 1
    x = 1
  end

  defrel constructed_list([h | t]) do
    ordered_values(h, last)
    append([last], [], t)
  end

  defrel counted_construction(n) do
    constructed_list(xs)
    length(xs, n)
  end

  @doc "The list built across two calls is counted without storing it or its calls."
  @spec construction() :: Statement.t()
  example construction do
    rels = [counted_construction(), constructed_list(), ordered_values()]
    {:ok, statement, _trace} = Pipeline.run(EUser.plain(), %Statement{rels: rels, args: [:_]})

    assert Derivation.root(Statement.derivation(statement), :counted_construction) ==
             {:counted_construction, [2]}

    assert Alloc.regions(Statement.alloc(statement)) == [counted_construction: 1, in: 1]
    statement
  end

  defrel rate(1, v), do: v = 5
  defrel rate(2, v), do: v = 6

  defrel nine_alone(v) do
    v = 7
    10 >= 100
  end

  defrel nine_alone(v) do
    v = 8
    rate(3, v)
  end

  defrel nine_alone(v) do
    v = 9
    3 >= 3
  end

  @doc """
  A comparison of numbers that never holds makes its clause one that never holds, and so does a
  call that no clause of its relation can answer. Neither is a relation to call.
  """
  @spec calls_without_an_answer() :: Zkfol.Ast.pred()
  example calls_without_an_answer do
    {:ok, pred, alloc} = Phi.compile(nine_alone())
    assert [%Alloc.Member{relation: :nine_alone}] = alloc.members
    linked = Alloc.link(pred, alloc)

    for {v, clause} <- [{7, 0}, {8, 1}, {9, 2}] do
      fact = {:nine_alone, [v]}
      lay = Lay.of(%Derivation{facts: [fact], clauses: [{fact, clause}]}, alloc)
      assert Semantics.valid?(linked, Lay.witness(lay)) == (v == 9)
      assert match?({:ok, _derivation}, Al.derived(nine_alone(), [v])) == (v == 9)
    end

    linked
  end

  defrel beside(5, a1, h) do
    h = a1 + 5
  end

  @doc "A place of the head without a name goes by its position, and shares it with no other place."
  @spec a_place_without_a_name() :: Statement.t()
  example a_place_without_a_name do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [beside()], args: [5, 7, 12]})

    {:ok, opened} = Statement.opened(statement, [1, 2, 3])

    assert [{"beside.a1'", five, 1}, {"in", _, 1}, {"beside.a1", seven, 1}, {"beside.h", _, 1}] =
             Statement.claims(opened)

    assert five != seven
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel alternatives(x, x)

  defrel alternatives(x, y) do
    natural(offset)
    y = x + offset
    1 = 2
  end

  defrel selected(x, y) do
    alternatives(x, y)
  end

  @doc "The contradicted alternative is discarded, and its local cell with it."
  @spec selected_alternative() :: Statement.t()
  example selected_alternative do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [selected(), alternatives()], args: [3, :_]})

    assert Derivation.root(Statement.derivation(statement), :selected) == {:selected, [3, 3]}
    assert Alloc.regions(Statement.alloc(statement)) == [selected: 2, in: 1]
    statement
  end

  defrel apart(a, b, squared) do
    squared = reify(a = b)
  end

  defrel apart_by_a_call(a, b, squared) do
    apart(a, b, one)
    squared = one * 1 + reify(1 = 1)
  end

  defrel more(a, b, v) do
    v = reify(a > b)
  end

  @doc "A reified equation is a number, the square of what its sides are apart. A call is none."
  @spec reified_equations() :: [Statement.t()]
  example reified_equations do
    assert {:error, {:unliftable_term, _reified} = refusal} = Phi.compile(more())
    assert {:error, ^refusal} = Al.derived(more(), [2, 1, :_])

    for relation <- [apart(), apart_by_a_call()], {a, b, squared} <- [{5, 5, 0}, {3, 7, 16}] do
      {:ok, statement, _trace} =
        Pipeline.run(EUser.plain(), Statement.of(relation, args: [a, b, :_]))

      assert Derivation.root(Statement.derivation(statement), relation.name) ==
               {relation.name, [a, b, squared]}

      assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
      statement
    end
  end

  defrel spanned(n) do
    n = len
  end

  @doc "`len` is the number of columns the witness has."
  @spec trace_length() :: Statement.t()
  example trace_length do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [spanned()], args: [1]})

    witness = Statement.witness(statement)
    assert Interpretation.len(witness) == 1
    assert Semantics.valid?(Statement.pred(statement), witness)
    statement
  end

  defrel capped(fee, spent, out) do
    fee + rest = 100
    spent = out + fee
  end

  defrel chained(v) do
    x + 100 = v
    y = x
    y + rest = 7
  end

  defrel offset(v) do
    v = 7
    x + 100 = 50
  end

  defrel nearly(v, o) do
    v - 5 < o
  end

  defrel below_ten(d) do
    d < 10
  end

  defrel handed(v, o) do
    below_ten(v - o)
  end

  defrel handed_in_a_list(v, o) do
    each([v - 5, o], below_ten())
  end

  defrel carried(v, o) do
    each([o], lte(v - 5))
  end

  defrel next(d, e) do
    e = d + 1
  end

  defrel handed_one_below(v) do
    next(-1, v)
  end

  defrel listed_first(v) do
    pair = [v, v - 5]
    nth(1, pair, v)
  end

  @doc """
  A name that the clause is solved for has no cell, nor has a sum that a call hands over. Each is
  a natural all the same, as a cell is, so the predicate holds where the solver has an answer. A
  comparison takes sums as they are.
  """
  @spec numbers_without_a_cell() :: [Zkfol.Ast.pred()]
  example numbers_without_a_cell do
    for {relation, held, others} <- [
          {capped(), [[40, 1000, 960], [100, 100, 0]], [[101, 1000, 899], [1000, 1000, 0]]},
          {chained(), [[100], [107]], [[99], [108]]},
          {offset(), [], [[7]]},
          {nearly(), [[3, 0], [9, 5]], [[10, 5]]},
          {handed(), [[7, 7], [16, 7]], [[6, 7], [17, 7]]},
          {handed_in_a_list(), [[5, 9], [14, 0]], [[4, 9], [15, 0]]},
          {carried(), [[5, 0], [7, 9]], [[4, 0], [7, 1]]},
          {handed_one_below(), [], [[0]]},
          {listed_first(), [[5], [9]], [[4]]}
        ] do
      {:ok, pred, alloc} = Phi.compile(relation)
      linked = Alloc.link(pred, alloc)

      for args <- held ++ others do
        fact = {relation.name, args}
        lay = Lay.of(%Derivation{facts: [fact], clauses: [{fact, 0}]}, alloc)
        assert Semantics.valid?(linked, Lay.witness(lay)) == args in held
        assert match?({:ok, _derivation}, Al.derived(relation, args)) == args in held
      end

      linked
    end
  end

  defrel above_five(v) do
    v = root * root
    rest = root - 5
  end

  @doc "So is a name that comes to a sum of others with a cell of their own."
  @spec a_sum_of_cells() :: Zkfol.Ast.pred()
  example a_sum_of_cells do
    {:ok, pred, alloc} = Phi.compile(above_five())
    linked = Alloc.link(pred, alloc)

    for {root, held} <- [{0, false}, {4, false}, {5, true}, {9, true}] do
      fact = {:above_five, [root * root]}
      ran = %Derivation{facts: [fact], clauses: [{fact, 0}], bindings: [{fact, %{root: root}}]}
      assert Semantics.valid?(linked, Lay.witness(Lay.of(ran, alloc))) == held
    end

    linked
  end

  defrel summed(v, fee, out) do
    total = fee + out
    v = total * 2 + tip
    tip = fee * out + 3
  end

  defrel left_over(v, fee, out) do
    all = rest + fee
    rest = v - out
    more = all + rest
  end

  defrel stated(v, out) do
    v >= out
    rest = v - out
  end

  @doc """
  A sum or a product of naturals with nothing taken away is one by itself, and takes no check. A
  number that others are made of is checked once, and so is one that the clause compares.
  """
  @spec checked_once() :: [Zkfol.Ast.pred()]
  example checked_once do
    for {relation, checks} <- [{summed(), 0}, {left_over(), 1}, {stated(), 1}] do
      {:ok, pred, _alloc} = Phi.compile(relation)

      assert checks ==
               Ast.reduce(pred, 0, fn
                 {:natural, _sum}, n -> n + 1
                 _node, n -> n
               end)

      pred
    end
  end

  @doc """
  A shell orders its atoms by when it met them, and a map of names goes by that. The compiler takes
  the names of a clause by the alphabet, so a relation has one statement in every shell. Here the
  names of one clause are met in two orders.
  """
  @spec one_statement_in_every_shell() :: Ast.pred()
  example one_statement_in_every_shell do
    [one, other] =
      for {shell, met} <- [{"one", & &1}, {"other", &Enum.reverse/1}] do
        name = fn part, k -> {:var, String.to_atom("#{shell}_#{part}#{k}")} end
        for k <- met.(Enum.to_list(10..29)), part <- met.(~w(a b p x y)), do: name.(part, k)

        # Each of a and b can be worked out in two ways, and is a natural if the other is.
        pairs =
          for k <- 10..29 do
            [a, b, p, x, y] = for part <- ~w(a b p x y), do: name.(part, k)

            [
              {:eq, x, {:add, a, 5}},
              {:eq, y, {:add, b, 5}},
              {:eq, a, {:add, b, p}},
              {:eq, b, {:mul, a, p}}
            ]
          end

        head = for k <- 10..29, part <- ~w(p x y), do: name.(part, k)
        paired = %Rel{name: :paired, arity: 60, clauses: [{head, Enum.concat(pairs)}]}
        {:ok, pred, alloc} = Phi.compile(paired)
        Alloc.link(pred, alloc)
      end

    assert one == other
    one
  end

  defrel three_long(xs) do
    length(xs, 3)
  end

  defrel twelve_long(xs) do
    length(xs, 12)
  end

  @doc "A longer list costs a counted recursion columns, not rows."
  @spec counted_lists() :: [Statement.t()]
  example counted_lists do
    [short, long] =
      for {sized, n} <- [{three_long(), 3}, {twelve_long(), 12}] do
        {:ok, statement, _trace} =
          Pipeline.run(EUser.plain(), %Statement{rels: [sized], args: [Enum.to_list(1..n)]})

        assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
        statement
      end

    assert Alloc.width(Statement.alloc(short)) == Alloc.width(Statement.alloc(long))
    [short, long]
  end

  defrel found([x | _], x)

  defrel found([_ | xs], x) do
    found(xs, x)
  end

  defrel found_in_eight(xs, x) do
    array([8], xs)
    found(xs, x)
  end

  defrel found_in_sixteen(xs, x) do
    array([16], xs)
    found(xs, x)
  end

  @doc "A declared array handed to a relation as a list costs no row per element."
  @spec arrays_as_lists() :: [Statement.t()]
  example arrays_as_lists do
    [short, long] =
      for {held, n} <- [{found_in_eight(), 8}, {found_in_sixteen(), 16}] do
        statement = %Statement{rels: [held, found()], args: [Enum.to_list(1..n), n]}
        {:ok, statement, _trace} = Pipeline.run(EUser.plain(), statement)

        assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
        statement
      end

    assert Alloc.width(Statement.alloc(short)) == Alloc.width(Statement.alloc(long))
    [short, long]
  end
end
