defmodule Examples.EPassed do
  @moduledoc "I am the passed reading's evidence: a prim reads the same through a handed name."

  use ExExample
  use Zkfol

  import ExUnit.Assertions

  alias Examples.EAst
  alias Examples.EUser
  alias Zkfol.{Al, Alloc, Ast, Derivation, Lay, Prover}
  alias Zkfol.Phi
  alias Zkfol.Pipeline
  alias Zkfol.Refusal
  alias Zkfol.Semantics
  alias Zkfol.Statement

  defrel add(k, x, y) do
    y = x + k
  end

  @doc "An equation's local name stays a variable even when a relation has the same name."
  @spec equation_local_name() :: Derivation.t()
  example equation_local_name do
    root =
      rel do
        local_number(x) do
          add = 3
          x = add + 1
        end
      end

    {:ok, derivation} = Al.derived(root, [:_])
    assert Derivation.root(derivation, :local_number) == {:local_number, [4]}
    derivation
  end

  defrel bound_callback(f, x, y) do
    f(x)
    add(1, x, y)
    f = natural()
  end

  @doc "A local or head callback binds in every goal order, including across another call."
  @spec callback_goal_order() :: [Lay.t()]
  example callback_goal_order do
    root = bound_callback()
    [{head, body}] = root.clauses

    for {params, args} <- [{head, [:_, 7, :_]}, {tl(head), [7, :_]}],
        a <- body,
        b <- body,
        b != a,
        c <- body,
        c not in [a, b] do
      rel = %{root | arity: length(params), clauses: [{params, [a, b, c]}]}
      {:ok, pred, alloc} = Phi.compile(rel, nil, args)
      {:ok, derivation} = Al.derived(rel, args)
      {:bound_callback, answer} = Derivation.root(derivation, :bound_callback)
      assert Enum.take(answer, -2) == [7, 8]
      lay = Lay.of(derivation, alloc)
      assert Semantics.valid?(Alloc.link(pred, alloc), Lay.witness(lay))
      assert {:error, {:no_answer, _}} = Al.derived(rel, List.replace_at(args, -1, 9))
      lay
    end
  end

  defrel invoke(f, x, y), do: f(x, y)

  defrel captured_callback(k, x, y) do
    f.(x, y)
    f = invoke(add(k * k + 1))
  end

  @doc "Nested closures capture private arithmetic through equality and retain its constraints."
  @spec callback_captures() :: [Lay.t()]
  example callback_captures do
    root = captured_callback()
    {:ok, pred, alloc} = Phi.compile(root, nil, [2, 7, :_])
    linked = Alloc.link(pred, alloc)

    for {k, x} <- [{2, 7}, {5, 4}] do
      assert {:ok, ^pred, ^alloc} = Phi.compile(root, nil, [k, x, :_])
      {:ok, derivation} = Al.derived(root, [k, x, :_])
      assert Derivation.root(derivation, root.name) == {root.name, [k, x, k * k + x + 1]}
      lay = Lay.of(derivation, alloc)
      witness = Lay.witness(lay)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove(linked, witness)
      {:ok, [{_name, row, column} | _presence]} = Lay.claims(lay, [3])
      refute Semantics.valid?(linked, EAst.tamper(witness, row, column, k * k + x))
      lay
    end
  end

  defrel capped(x, _y) do
    x = gte(10)
  end

  defrel capped(x, x)

  @doc """
  I am a number that a line sets equal to a relation. A number is never one, so the clause with that
  line does not hold, and neither the solver nor the predicate answers by it.
  """
  @spec a_number_is_no_relation() :: Lay.t()
  example a_number_is_no_relation do
    {:ok, pred, alloc} = Phi.compile(capped(), nil, [5, 7])

    laid = fn args, clause ->
      fact = {:capped, args}
      Lay.of(%Derivation{facts: [fact], clauses: [{fact, clause}]}, alloc)
    end

    holds? = &Semantics.valid?(Alloc.link(pred, alloc), Lay.witness(laid.(&1, &2)))

    assert {:error, {:no_answer, _}} = Al.derived(capped(), [5, 7])
    for clause <- [0, 1], do: refute(holds?.([5, 7], clause))

    assert {:ok, _derivation} = Al.derived(capped(), [7, 7])
    assert holds?.([7, 7], 1)
    laid.([7, 7], 1)
  end

  defrel counted(xs) do
    each(xs, natural())
  end

  @spec passed_reading() :: Statement.t()
  example passed_reading do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [counted()], args: [[3, 0, 7]]})

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel narrow(x) do
    all_distinct(x)
  end

  defrel pick(i, x, v) do
    nth(i, x, v)
  end

  @doc "One compiled read accepts different private indices and values, but rejects wrong answers."
  @spec cached_indexed_read() :: [Zkfol.Interpretation.t()]
  example cached_indexed_read do
    {:ok, empty, allocation} = Phi.compile(pick(), [pick()], [1, [], :_])
    fact = {:pick, [1, [], 10]}
    attempted = %Derivation{facts: [fact], clauses: [{fact, 0}]}
    witness = attempted |> Lay.of(allocation) |> Lay.witness()
    assert {:error, _refusal} = Prover.prove(Alloc.link(empty, allocation), witness)

    {:ok, pred, alloc} = Phi.compile(pick(), [pick()], [1, [10, 20], :_])
    linked = Alloc.link(pred, alloc)

    for {i, xs} <- [{1, [10, 20]}, {2, [10, 20]}, {1, [30, 40]}, {2, [30, 40]}] do
      {:ok, again, layout} = Phi.compile(pick(), [pick()], [i, xs, :_])
      assert Alloc.link(again, layout) == linked
      {:ok, derivation} = Al.derived(pick(), [i, xs, :_])
      assert Derivation.root(derivation, :pick) == {:pick, [i, xs, Enum.at(xs, i - 1)]}
      witness = derivation |> Lay.of(alloc) |> Lay.witness()
      assert {:ok, %Prover.Report{}, _id} = Prover.prove(linked, witness)

      for args <- [[i, xs, Enum.at(xs, 2 - i)], [0, xs, hd(xs)], [3, xs, hd(xs)]] do
        fact = {:pick, args}
        forged = %Derivation{facts: [fact], clauses: [{fact, 0}]}
        witness = forged |> Lay.of(alloc) |> Lay.witness()
        refute Semantics.valid?(linked, witness)
        assert {:error, _refusal} = Prover.prove(linked, witness)
      end

      witness
    end
  end

  defrel first(xs, out) do
    nth(1, xs, out)
  end

  @doc "A literal index selects a whole row."
  @spec first_row() :: Statement.t()
  example first_row do
    rows = [[10, 20], [30, 40]]

    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [first()], args: [rows, :_]})

    assert Derivation.root(Statement.derivation(statement), :first) == {:first, [rows, [10, 20]]}
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  @doc "A private index selects a row through nth's clauses."
  @spec picked_row() :: Statement.t()
  example picked_row do
    rows = [[10, 20], [30, 40]]

    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [pick()], args: [2, rows, :_]})

    assert Derivation.root(Statement.derivation(statement), :pick) == {:pick, [2, rows, [30, 40]]}
    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel odd_last(1, [out], out)

  defrel odd_last(n, [_head | tail], out) do
    n2 = n - 2
    odd_last(n2, tail, out)
  end

  @doc "A nonunit scalar step works with an undeclared list in term storage."
  @spec strided_last() :: Statement.t()
  example strided_last do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [odd_last()], args: [5, [10, 20, 30], :_]})

    assert Derivation.root(Statement.derivation(statement), :odd_last) ==
             {:odd_last, [5, [10, 20, 30], 30]}

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel last_call(n, [_head | tail], out) do
    n1 = n - 1
    last_step(n1, tail, out)
  end

  defrel last_step(1, xs, out) do
    xs = [out]
  end

  defrel last_step(n, xs, out) do
    last_call(n, xs, out)
  end

  @doc "Mutually recursive calls share an undeclared list through term storage."
  @spec mutual_last() :: Statement.t()
  example mutual_last do
    rels = [last_call(), last_step()]

    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: rels, args: [3, [10, 20, 30], :_]})

    assert Derivation.root(Statement.derivation(statement), :last_call) ==
             {:last_call, [3, [10, 20, 30], 30]}

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel loose_last(1, [out], out)
  defrel loose_last(1, [_head, out], out)

  defrel loose_last(n, [_head | tail], out) do
    n1 = n - 1
    loose_last(n1, tail, out)
  end

  defrel loose_last(n, [_head | tail], out) do
    n2 = n - 2
    loose_last(n2, tail, out)
  end

  @doc "Alternative bases and strides work without inferring the list length."
  @spec loosely_stepped() :: Statement.t()
  example loosely_stepped do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [loose_last()], args: [3, [10, 20], :_]})

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel last_at(5, [out], out)
  defrel last_at(6, [_head, out], out)

  defrel last_at(n, [_head, next | tail], out) do
    n1 = n - 1
    last_at(n1, [next | tail], out)
    n2 = n - 2
    last_at(n2, tail, out)
  end

  @doc "Different bases and strides constrain the same list through ordinary calls."
  @spec agreeing_bases() :: Statement.t()
  example agreeing_bases do
    {:ok, statement, _trace} =
      Pipeline.run(EUser.plain(), %Statement{rels: [last_at()], args: [7, [10, 20, 30], :_]})

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel reads(xs, i, first, selected) do
    nth(1, [42], constant)
    constant = 42
    nth(1, xs, first)
    nth(i, xs, selected)
  end

  @doc "Stored terms share one read predicate across private indices, beside an optimized read."
  @spec stored_indexed_reads() :: [Lay.t()]
  example stored_indexed_reads do
    {:ok, pred, alloc} = Phi.compile(reads(), nil, [[9, [4, 5], 7], 1, :_, :_])
    linked = Alloc.link(pred, alloc)

    for {xs, i} <- [{[9, [4, 5], 7], 1}, {[11, [6, 8], 13], 3}] do
      assert {:ok, ^pred, ^alloc} = Phi.compile(reads(), nil, [xs, i, :_, :_])
      {:ok, derivation} = Al.derived(reads(), [xs, i, :_, :_])
      assert Derivation.root(derivation, :reads) == {:reads, [xs, i, hd(xs), Enum.at(xs, i - 1)]}
      lay = Lay.of(derivation, alloc)
      witness = Lay.witness(lay)
      assert Semantics.valid?(linked, witness)
      assert {:ok, %Prover.Report{}, _id} = Prover.prove(linked, witness)

      for {parameter, wrong} <- [{4, 1}, {2, 0}, {2, length(xs) + 1}] do
        {:ok, [{_name, row, column} | _cells]} = Lay.claims(lay, [parameter])

        forged = EAst.tamper(witness, row, column, wrong)

        refute Semantics.valid?(linked, forged)
        assert {:error, _refusal} = Prover.prove(linked, forged)
      end

      lay
    end
  end

  defrel total([], 0)

  defrel total([h | t], sum) do
    h > 0
    total(t, rest)
    sum = h + rest
  end

  defrel combined(xs, sum) do
    with_total(xs, total(), sum)
  end

  defrel with_total(xs, f, sum) do
    f([1, 2], a)
    total(xs, b)
    sum = a + b
  end

  @doc "A literal sum and a private list's sum compose, including when both calls return the same fact."
  @spec sums_compose() :: [Statement.t()]
  example sums_compose do
    for xs <- [[4, 5], [1, 2], [7, 8, 9]] do
      {:ok, statement, _trace} =
        Pipeline.run(EUser.plain(), %Statement{rels: [combined()], args: [xs, :_]})

      assert Derivation.root(Statement.derivation(statement), :combined) ==
               {:combined, [xs, 3 + Enum.sum(xs)]}

      assert {:ok, %Prover.Report{}, _id} =
               Prover.prove(Statement.pred(statement), Statement.witness(statement))

      statement
    end
  end

  defrel listed([x | _], x)

  defrel listed([_ | xs], x) do
    listed(xs, x)
  end

  defrel among(vs, x) do
    listed(vs, x)
  end

  defrel all_among(xs, vs) do
    each(xs, among(vs))
  end

  @doc "A passed relation holds a list as readily as a number."
  @spec relation_holding_a_list() :: Statement.t()
  example relation_holding_a_list do
    statement = %Statement{rels: [all_among(), among(), listed()], args: [[2, 3], [1, 2, 3, 4]]}
    {:ok, statement, _trace} = Pipeline.run(EUser.plain(), statement)

    assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
    statement
  end

  defrel agreed(f, f, x), do: f(x)
  defrel agreed_limit(a, b, x), do: agreed(lte(a + 1), lte(b * 2), x)
  defrel unlike_limits(a, b, x), do: agreed(lte(a), gte(b), x)

  defrel all_of(r, xs), do: each(xs, r)

  defrel within(rs, x) do
    rs = all_of(r)
    r.(x)
  end

  defrel limit_within(a, x), do: within(all_of(lte(a)), x)

  @doc """
  Two relations that are passed on are equal where they are one with equal arguments, so a clause
  can read an argument back.
  """
  @spec equal_relations() :: [Ast.pred()]
  example equal_relations do
    for {relation, held, others} <- [
          {agreed_limit(), [[5, 3, 6], [1, 1, 9]], [[5, 4, 9], [5, 3, 5]]},
          {unlike_limits(), [], [[5, 5, 5]]},
          {limit_within(), [[4, 5], [5, 5]], [[5, 4]]}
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

  defrel chosen(0, 0, _g, _x)
  defrel chosen(1, f, f, _x)
  defrel chosen(2, f, _g, x), do: f(x)
  defrel chosen(3, _f, g, x), do: g(x)
  defrel chosen_limit(n, a, b, x), do: chosen(n, lte(a), gte(b), x)

  @doc """
  A call of a relation with several clauses holds each head to the relations that it hands over:
  none of them is a number, and two different ones are not one. The limits are 0, so what the
  relations carry is equal to the head's number and to each other.
  """
  @spec a_call_compares_relations() :: [Derivation.t()]
  example a_call_compares_relations do
    {:ok, pred, alloc} = Phi.compile(chosen_limit())
    {:ok, derivation} = Al.derived(chosen_limit(), [2, 0, 0, 0])
    {:chosen, [2 | handed]} = Derivation.root(derivation, :chosen)

    for clause <- 0..3 do
      {called, root} = {{:chosen, [clause | handed]}, {:chosen_limit, [clause, 0, 0, 0]}}

      ran = %Derivation{
        facts: [called, root],
        consumed: [{root, [called]}],
        clauses: [{called, clause}, {root, 0}]
      }

      witness = ran |> Lay.of(alloc) |> Lay.witness()
      solved = Al.derived(chosen_limit(), [clause, 0, 0, 0])
      assert Semantics.valid?(Alloc.link(pred, alloc), witness) == clause in [2, 3]
      assert match?({:ok, _derivation}, solved) == clause in [2, 3]
      ran
    end
  end

  defrel less_a_fee(value, fee, out) do
    value = out + fee
  end

  defrel called_with_two(v), do: less_a_fee(v, 3)
  defrel called_with_four(v), do: less_a_fee(v, 3, 4, 5)
  defrel passed_for_two(v), do: each([v], less_a_fee(7))
  defrel passed_with_four(v), do: each([v], less_a_fee(7, 3, 4, 5))

  @doc """
  A call has an argument for each parameter of its relation, and so has one by a passed relation
  together with what that carries. The refusal names the relation and both numbers.
  """
  @spec as_many_arguments_as_parameters() :: [Refusal.t()]
  example as_many_arguments_as_parameters do
    for {relation, arguments, solved} <- [
          {called_with_two(), 2, :arity_mismatch},
          {called_with_four(), 4, :arity_mismatch},
          {passed_for_two(), 2, :no_answer},
          {passed_with_four(), 4, :arity_mismatch}
        ] do
      refusal =
        {:arity_mismatch, %{relation: :less_a_fee, parameters: 3, arguments: arguments}}

      assert {:error, ^refusal} = Phi.compile(relation)
      assert {:error, {^solved, _detail}} = Al.derived(relation, [7])
      refusal
    end
  end

  defrel moved(value, out, less_a_fee) do
    less_a_fee(value, 3, out)
    less_a_fee = 1
  end

  defrel moved_by_one(value, out, by), do: moved(value, out, by)
  defrel moved_unsaid(value, out, less_a_fee), do: less_a_fee(value, 3, out)
  defrel passed_a_number(value, _out, _by), do: each([value], 3)

  @doc """
  A call by the name of a parameter calls the relation that the parameter holds. One that holds a
  number may have the name of a relation by mistake, so the refusal says which name is called.
  """
  @spec a_parameter_that_is_no_relation() :: [Refusal.t()]
  example a_parameter_that_is_no_relation do
    for {relation, called} <- [
          {moved(), :less_a_fee},
          {moved_by_one(), :by},
          {moved_unsaid(), :less_a_fee},
          {passed_a_number(), 3}
        ] do
      assert {:error, {:not_a_relation, %{called: ^called}} = refusal} = Phi.compile(relation)
      assert {:error, {:no_answer, _relation}} = Al.derived(relation, [7, 4, 1])
      refusal
    end
  end

  @doc "The clauses of one relation have one number of parameters, or its declaration raises."
  @spec clauses_have_the_same_parameters() :: [String.t()]
  example clauses_have_the_same_parameters do
    for declared <- [
          quote do
            defmodule Unlike do
              use Zkfol.Lang
              defrel unlike(a, b), do: a = b
              defrel unlike(a), do: a = 1
            end
          end,
          quote do
            rel do
              unlike(a, b) do
                a = b
              end

              unlike(1)
            end
          end
        ] do
      raised = assert_raise ArgumentError, fn -> Code.eval_quoted(declared, [], __ENV__) end
      assert raised.message =~ "the clauses of unlike have 2 and 1 parameters"
      raised.message
    end
  end
end
