defmodule Examples.EPhi do
  @moduledoc "I am the lowering's evidence: inlined calls keep their locals, aliases and goal order."

  use ExExample
  use Zkfol

  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EAlloc
  alias Examples.EUser
  alias Zkfol.Al
  alias Zkfol.Alloc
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
