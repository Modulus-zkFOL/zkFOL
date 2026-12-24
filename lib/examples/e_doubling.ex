defmodule Examples.EDoubling do
  @moduledoc "I am the doubling rewrite's evidence: one predicate for every n."

  use ExExample

  import ExUnit.Assertions
  import Zkfol.Prims, only: [mod: 0]
  require Zkfol.Lang

  alias Examples.EUser
  alias Zkfol.Ast
  alias Zkfol.Doubling
  alias Zkfol.Interpretation
  alias Zkfol.Lang.Rel
  alias Zkfol.Log
  alias Zkfol.Pipeline
  alias Zkfol.Semantics
  alias Zkfol.Statement

  @mod 7919

  @spec rewritten_fibonacci(pos_integer()) :: Statement.t()
  example rewritten_fibonacci(n \\ 8) do
    {:ok, rewritten, _trace} =
      Pipeline.run(doubling(), %Statement{rels: [EUser.fib()], args: [n]})

    {:ok, statement} = Statement.opened(rewritten, [:r, :e])
    witness = Statement.witness(statement)

    assert claimed(statement) == EUser.fib(n)

    assert Semantics.valid?(Statement.pred(statement), witness)

    statement
  end

  @doc """
  What an act opens of a recurrence is the recurrence's own, by its place or by its name, and then
  it is proved as it is. The kernel's parameters have names of their own.
  """
  @spec a_recurrence_is_public_as_itself() :: [Statement.t()]
  example a_recurrence_is_public_as_itself do
    for {public, told} <- [
          {[1, 2], [{"fib.x", 10}, {"fib.v", 55}]},
          {[:x, :v], [{"fib.x", 10}, {"fib.v", 55}]},
          {[{:fib, :v}], [{"fib.v", 55}]},
          {[:r], [{"kernel.r", 55}]}
        ] do
      ran = Zkfol.emit(EUser.fib(), args: [10, 55], public: public)
      statement = Log.Run.final_stage(ran)
      witness = Statement.witness(statement)

      assert told ==
               for(
                 {name, row, x} <- Statement.claims(statement),
                 name != "in",
                 do: {name, Interpretation.at(witness, row, x)}
               )

      statement
    end
  end

  @doc "A recurrence whose first value is below 0 has no such fact, and the kernel does not count with it."
  @spec a_recurrence_starts_with_facts() :: Zkfol.Refusal.t()
  example a_recurrence_starts_with_facts do
    below =
      Zkfol.Lang.rel do
        below(1, -1)
        below(2, 3)

        below(n, v) do
          n > 2
          n1 = n - 1
          below(n1, a)
          n2 = n - 2
          below(n2, b)
          v = a + b
        end
      end

    source = %Statement{rels: [below], args: [3, 2]}
    assert {:ok, ^source} = Doubling.run(source, [])

    assert {:error, _pass, refusal = {:no_answer, _}, _trace} =
             Pipeline.run(Pipeline.default(), source)

    refusal
  end

  @doc "I am fibonacci reduced at every step: the source that says what it reduces by."
  @spec fibm_rel(pos_integer()) :: Rel.t()
  def fibm_rel(m \\ @mod) do
    Zkfol.Lang.rel do
      fibm(1, 1)
      fibm(2, 1)

      fibm(x, v) do
        x > 2
        x1 = x - 1
        fibm(x1, v1)
        x2 = x - 2
        fibm(x2, v2)
        mod(v1 + v2, ^m, v)
      end
    end
  end

  @spec rewritten_fibonacci_mod(pos_integer(), pos_integer()) :: Statement.t()
  example rewritten_fibonacci_mod(n \\ 1_000, mod \\ @mod) do
    {:ok, rewritten, _trace} =
      Pipeline.run(doubling(), %Statement{rels: [fibm_rel(mod)], args: [n]})

    {:ok, statement} = Statement.opened(rewritten, [:r, :e])
    witness = Statement.witness(statement)

    assert claimed(statement) == fib_mod(n, mod)

    assert Semantics.valid?(Statement.pred(statement), witness)

    statement
  end

  @spec one_predicate_for_every_n() :: Ast.pred()
  example one_predicate_for_every_n do
    small = rewritten_fibonacci(100)
    large = rewritten_fibonacci(10_000)

    assert Statement.pred(small) == Statement.pred(large)
    assert Interpretation.len(Statement.witness(small)) == 7
    assert Interpretation.len(Statement.witness(large)) == 14
    Statement.pred(small)
  end

  @doc "At a base case the statement says the index that was asked for beside its value."
  @spec a_base_case_keeps_its_index() :: [Statement.t()]
  example a_base_case_keeps_its_index do
    [first, second] =
      for n <- [1, 2] do
        {:ok, statement, _} = Pipeline.run(doubling(), Statement.of(EUser.fib(), args: [n, 1]))
        assert Zkfol.Derivation.root(Statement.derivation(statement), :one) == {:one, [n, 1]}
        assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))
        statement
      end

    refute Semantics.valid?(Statement.pred(first), Statement.witness(second))
    [first, second]
  end

  @doc "Fibonacci finds a missing input, accepts its answer, and refuses another."
  @spec fibonacci_questions() :: Statement.t()
  example fibonacci_questions do
    for n <- [1, 2, 8] do
      answer = EUser.fib(n)
      source = Statement.of(EUser.fib(), args: [n, answer])
      assert {:ok, rewritten, _} = Pipeline.run(Pipeline.default(), source)
      assert Semantics.valid?(Statement.pred(rewritten), Statement.witness(rewritten))

      assert {:error, _pass, {:no_answer, _}, _} =
               Pipeline.run(Pipeline.default(), %{source | args: [n, answer + 1]})
    end

    {:ok, statement, _trace} =
      Pipeline.run(Pipeline.default(), Statement.of(EUser.fib(), args: [:_, 21]))

    witness = Statement.witness(statement)
    assert Zkfol.Derivation.root(Statement.derivation(statement), :fib) == {:fib, [8, 21]}
    assert Semantics.valid?(Statement.pred(statement), witness)
    statement
  end

  @doc "A recurrence that subtracts has its answers in naturals where its kernel goes below 0."
  @spec a_recurrence_that_subtracts() :: [Statement.t()]
  example a_recurrence_that_subtracts do
    steady =
      Zkfol.Lang.rel do
        steady(1, 1)
        steady(2, 1)

        steady(n, v) do
          n > 2
          n1 = n - 1
          steady(n1, a)
          n2 = n - 2
          steady(n2, b)
          v = 2 * b - a
        end
      end

    for n <- [3, 7] do
      source = Statement.of(steady, args: [n, 1])
      assert {:ok, statement, _} = Pipeline.run(Pipeline.default(), source)
      assert Zkfol.Derivation.root(Statement.derivation(statement), :steady) == {:steady, [n, 1]}
      assert Semantics.valid?(Statement.pred(statement), Statement.witness(statement))

      assert {:error, _pass, {:no_answer, _}, _} =
               Pipeline.run(Pipeline.default(), %{source | args: [n, 2]})

      statement
    end
  end

  @doc "Guards, shared variables and modular quotients keep the same answer with or without rewriting."
  @spec constrained_recurrences() :: [Statement.t()]
  example constrained_recurrences do
    guarded =
      Zkfol.Lang.rel do
        guarded(1, 1)
        guarded(2, 1)

        guarded(n, v) do
          n > 10
          n1 = n - 1
          guarded(n1, a)
          n2 = n - 2
          guarded(n2, b)
          v = a + b
        end
      end

    constrained =
      Zkfol.Lang.rel do
        constrained(1, 1)
        constrained(2, 1)

        constrained(n, v) do
          n > 2
          v = 999
          n1 = n - 1
          constrained(n1, a)
          n2 = n - 2
          constrained(n2, b)
          v = a + b
        end
      end

    shared =
      Zkfol.Lang.rel do
        shared(1, 1)
        shared(2, 1)

        shared(n, v) do
          n > 2
          n1 = n - 1
          shared(n1, a)
          n2 = n - 2
          shared(n2, a)
          v = a + a
        end
      end

    difference =
      Zkfol.Lang.rel do
        difference(1, 0)
        difference(2, 2)

        difference(n, r) do
          n > 2
          n1 = n - 1
          difference(n1, a)
          n2 = n - 2
          difference(n2, b)
          mod(a - b, 2, r)
        end
      end

    for rel <- [guarded, constrained, shared, difference] do
      source = Statement.of(rel, args: [4])
      assert Doubling.run(source, []) == {:ok, source}
      assert {:error, _pass, {:no_answer, _}, _} = Pipeline.run(EUser.plain(), source)
      assert {:error, _pass, {:no_answer, _}, _} = Pipeline.run(Pipeline.default(), source)
      source
    end
  end

  @doc "An optimizer declines custom meanings on the root, a helper or a helper's callee."
  @spec recurrence_meanings() :: [Statement.t()]
  example recurrence_meanings do
    fib = EUser.fib()
    zero = Zkfol.Lang.rel(do: natural(0))
    denied = "> 1 2"

    for rels <- [
          [%{fib | al: denied}],
          [fib, %{Zkfol.Prims.gt() | al: denied}],
          [fib, zero]
        ] do
      source = Statement.of(rels, args: [8, 21])
      assert Doubling.run(source, []) == {:ok, source}
      source
    end
  end

  @spec doubling() :: Pipeline.t()
  defp doubling, do: %Pipeline{passes: [{Doubling, []}]}

  @doc "I am the comparator loop: the recurrence stepped n times, reduced at every step."
  @spec fib_mod(pos_integer(), pos_integer()) :: non_neg_integer()
  def fib_mod(n, mod \\ @mod) do
    {value, _next} = Enum.reduce(1..n, {0, 1}, fn _, {a, b} -> {b, rem(a + b, mod)} end)
    value
  end

  @doc "I read the claimed result out of a rewritten statement's witness: the head claim."
  @spec claimed(Statement.t()) :: integer()
  def claimed(statement = %Statement{}) do
    [{_name, row, column} | _rest] = Statement.claims(statement)
    Interpretation.at(Statement.witness(statement), row, column)
  end
end
