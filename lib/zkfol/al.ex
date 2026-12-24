defmodule Zkfol.Al do
  @moduledoc """
  I translate FOL clauses to AL methods, install them, and call them with query arguments.
  Clause bodies run in source order. Terms map directly to AL terms, but a sum that a call hands
  over becomes a variable that equals it. Passed relations are AL compounds carrying their
  captured arguments.
  `len` becomes an AL variable; clauses constrain it with ordinary equations.

  ### Public API

  - `install/3`, `invoke/3`, `close/1`: install clauses, call a method, release its methods.
  - `result/1`: interpret an AL transaction result.
  - `derived/3`: run with AL tracing and return the derivation used by the prover.
  - `method/1`: map a relation name to its AL method name.
  """

  alias Zkfol.{Ast, Derivation, Log, Program, Refusal, Statement}
  alias Zkfol.Lang.{Rel, Term}

  @self AL.Var.var("_Self")
  @object AL.Var.var("_Object")
  @heap 256_000_000

  @type target :: Statement.t() | Rel.t() | [Rel.t()]
  @type result :: {:ok, AL.JAM.State.t()} | {:no, term()} | {:error, Refusal.t()}

  @doc "I install the translated clauses and return their object and prepared statement."
  @spec install(target(), [Statement.datum() | :_], keyword()) ::
          {:ok, AL.Object.t(), Statement.t()} | {:error, Refusal.t()}
  def install(target, arguments, opts), do: install(target, arguments, opts, false)

  defp install(target, arguments, opts, trace?) do
    with {:ok, [root | _] = rels} <- relations(target),
         {:ok, arguments} <- pad(arguments, root.arity),
         clauses = for(rel <- rels, clause <- rel.clauses, do: clause(rel, clause, trace?)),
         branch = branch(Keyword.get(opts, :branch)),
         {:ok, state} <- run([call(:new, [:object, @object]) | clauses], branch) do
      program = %AL.Object{
        id: AL.Var.subst(@object, state.active_choicepoint.store),
        branch: branch.id
      }

      {:ok, program, %Statement{rels: rels, args: arguments}}
    else
      {:no, reason} -> {:error, {:send_failed, %{reason: reason}}}
      {:error, _} = refusal -> refusal
    end
  catch
    {:refused, reason} -> {:error, reason}
  end

  @doc "I call the installed root with the prepared statement's arguments and optional AL tracing."
  @spec invoke(AL.Object.t(), Statement.t(), keyword()) :: result()
  def invoke(program, %Statement{rels: [root | _], args: arguments}, opts \\ []) do
    args = Enum.map(arguments, &query_argument/1)

    run(
      [call(method(root.name), [program.id | args ++ [fresh()]])],
      branch(program.branch),
      opts
    )
  end

  @doc "I distinguish an AL answer, exhausted search, and a resource refusal."
  @spec result(term()) :: result()
  def result(%AL{result: result}), do: result(result)
  def result({:atomic, {_bindings, _constraints, state}}), do: {:ok, state}

  def result({:aborted, %{reason: {:resource_limit_exceeded, n}}}),
    do: {:error, {:unresolved_within_budget, %{reductions: n}}}

  def result({:aborted, reason}), do: {:no, reason}
  def result(error), do: Refusal.from_al(error)

  @doc "I run the installed program with tracing and return its first derivation in naturals."
  @spec derived(target(), [Statement.datum() | :_], keyword()) ::
          {:ok, Derivation.t()} | {:error, Refusal.t()}
  def derived(target, arguments, opts \\ []) do
    with {:ok, program, source} <- install(target, arguments, opts, true) do
      name = Keyword.get(opts, :name, hd(source.rels).name)

      with {:ok, derivation} <- derive(program, source, Keyword.get(opts, :heap) || @heap) do
        Log.push(
          {:al_solved, %{name: name, count: length(derivation.facts), program: program}},
          Keyword.get(opts, :basedon)
        )

        {:ok, derivation}
      else
        {:no, _} -> {:error, {:no_answer, %{relation: name}}}
        {:error, _} = refusal -> refusal
      end
    end
  end

  @doc "I retract this program's methods, leaving other installed programs intact."
  @spec close(AL.Object.t()) :: :ok | {:error, Refusal.t()}
  def close(program = %AL.Object{}) do
    name = fresh()
    implementation = fresh()

    goals = [
      call(:forall, [
        AL.Block.new([AL.Goal.lower(:method, [program.id, name, implementation])]),
        AL.Block.new([AL.Goal.lower(:vm_retract_method, [program.id, name, implementation])])
      ])
    ]

    with {:ok, _} <- run(goals, branch(program.branch)), do: :ok
  end

  @doc "I prefix relation names so they cannot shadow native AL methods such as `concat`."
  @spec method(Term.name()) :: atom()
  def method(name), do: :"rel:#{Rel.name(name)}"

  defp clause(%Rel{al: {:definition, native}} = rel, {head, body}, trace?),
    do: clause(%{rel | al: native}, {head, if(trace?, do: body, else: [])}, trace?)

  defp clause(rel, {head, body}, trace?) do
    for term <- head,
        not Term.seatable?(term),
        do: throw({:refused, {:head_not_a_column, %{head: term}}})

    # Source locals must survive the call so the derivation can bind proof columns.
    locals = if trace?, do: Map.new(Term.names(head ++ body), &{&1, var(&1)}), else: %{}

    call(:defmethod, [
      @object,
      method(rel.name),
      [@self | Enum.map(head, &term/1) ++ [locals]],
      native(rel.al) ++ Enum.flat_map(body, &goal/1)
    ])
  end

  defp goal({:eq, left, right}) do
    {left, before} = sum(left)
    {right, more} = sum(right)
    before ++ more ++ [call(:=, [left, right])]
  end

  defp goal({:call, name, args}) do
    {args, before} = values(args)
    before ++ dispatch(name, args ++ [fresh()])
  end

  defp dispatch({:var, carrier}, args) do
    [name, prefix, supplied] = for _ <- 1..3, do: fresh()

    [
      call(:freeze, [
        var(carrier),
        [
          call(:functor, [var(carrier), name, prefix]),
          call(:concat, [prefix, args, supplied]),
          call(:send, [@self, name, supplied])
        ]
      ])
    ]
  end

  defp dispatch(name, args), do: [call(method(name), [@self | args])]

  # What a call takes for a term, beside the goals that find it. A sum is the number it comes to,
  # and so is one in a list, or one that a passed relation carries.
  defp value({:reify, {:eq, left, right}}), do: value(Ast.arithmetize(Ast.eq(left, right)))

  defp value(sum = {op, _, _}) when op in [:add, :mul] do
    {sum, before} = sum(sum)
    number = fresh()
    {number, before ++ [call(:=, [number, sum])]}
  end

  defp value({:cons, head, tail}) do
    {[head, tail], before} = values([head, tail])
    {[head | tail], before}
  end

  defp value({:papply, name, prefix}) do
    {prefix, before} = values(prefix)
    {call(method(name), prefix), before}
  end

  defp value(term), do: {term(term), []}

  defp values(terms) do
    {values, before} = terms |> Enum.map(&value/1) |> Enum.unzip()
    {values, Enum.concat(before)}
  end

  # AL adds numbers it does not know yet, and waits with a product of two until it knows one. So
  # such a product stands in a sum as the number it comes to.
  defp sum({:mul, left, right}) when not is_integer(left) and not is_integer(right) do
    {factors, before} = values([left, right])
    product = fresh()
    {product, before ++ [call(:=, [product, call(:*, factors)])]}
  end

  defp sum({op, left, right}) when op in [:add, :mul] do
    {left, before} = sum(left)
    {right, more} = sum(right)
    {call(if(op == :add, do: :+, else: :*), [left, right]), before ++ more}
  end

  defp sum(term), do: value(term)

  defp term(n) when is_integer(n), do: n
  defp term(nil), do: []
  defp term(:len), do: var(:len)
  defp term({:var, name}), do: var(name)
  defp term({:cons, head, tail}), do: [term(head) | term(tail)]
  defp term(term), do: throw({:refused, {:unliftable_term, %{term: term}}})

  defp native(nil), do: []

  defp native(text) do
    {:ok, %AL.Syntax.Result{program: goals}} = AL.Syntax.parse(text <> ".")
    goals
  end

  defp run(goals, branch, opts \\ []),
    do: goals |> AL.Goal.goals() |> AL.eval(nil, branch, opts) |> AL.post_commit() |> result()

  # Only the derivation leaves the capped process, not AL's search state.
  defp derive(program, source, heap) do
    {pid, ref} =
      spawn_monitor(fn ->
        Process.flag(:max_heap_size, %{size: heap, kill: true, error_logger: false})
        answer = invoke(program, source, trace: [:domino], failure: :bare)
        exit({:derived, first(answer, source.rels)})
      end)

    receive do
      {:DOWN, ^ref, :process, ^pid, {:derived, result}} ->
        result

      {:DOWN, ^ref, :process, ^pid, _} ->
        {:error, {:heap_exhausted, %{said: "the derivation exceeded #{heap} heap words"}}}
    end
  end

  # The first answer in naturals, as every number of a relation is one. An answer that needs a
  # negative number gives way to the next. So does one that comes to nothing with the numbers it
  # leaves open, and that is the refusal where no other answers.
  defp first({:ok, state}, rels) do
    case in_naturals(state, rels) do
      {:ok, derivation} ->
        {:ok, derivation}

      refused ->
        later = state |> AL.next_solution() |> result() |> first(rels)
        if match?({:ok, _}, later) or match?({:no, _}, refused), do: later, else: refused
    end
  end

  defp first(refused, _rels), do: refused

  # A number that AL leaves open is the least natural that its bounds allow, and others follow
  # from it.
  defp in_naturals(state = %AL.JAM.State{active_choicepoint: %{store: store}}, rels) do
    methods = Map.new(rels, &{method(&1.name), {&1.name, &1.arity}})
    derivation = Derivation.of(state, methods)
    facts = own(derivation, rels)

    numbers =
      Enum.flat_map(facts, fn {{_, args}, names} -> numbers(args) ++ Map.values(names) end)

    # The root's come first. Those of a fact go by the alphabet, and a name for which any number
    # will do, as _rest, comes last.
    by_name = fn {name, _value} -> {String.starts_with?("#{name}", "_"), name} end

    open =
      for {{relation, _args}, names} <- Enum.reverse(facts),
          {name, value} <- Enum.sort_by(names, by_name),
          open?(value, store),
          do: {relation, name, value}

    settled =
      for {_relation, _name, value} <- open, reduce: store do
        store -> least(value, store, state.branch)
      end

    cond do
      Enum.any?(numbers, &negative?(&1, store)) ->
        {:no, :negative}

      open == [] ->
        {:ok, derivation}

      Enum.any?(numbers, &(negative?(&1, settled) or open?(&1, settled))) ->
        [{relation, _name, _value} | _rest] = open
        names = for {^relation, name, _value} <- open, uniq: true, do: name
        {:error, {:number_left_open, %{relation: relation, names: names}}}

      true ->
        {:ok, Derivation.of(put_in(state.active_choicepoint.store, settled), methods)}
    end
  end

  # The facts of the relations, each with what its clause names. A comparison is left out: it
  # takes sums as they are, and a sum may be negative.
  defp own(derivation, rels) do
    own = for rel <- rels, not Rel.compares?(rel), do: rel.name
    for fact = {{relation, _args}, _names} <- derivation.bindings, relation in own, do: fact
  end

  # The numbers that a fact holds, also in a list or carried by a relation that is passed on.
  defp numbers([head | tail]), do: numbers(head) ++ numbers(tail)
  defp numbers(%AL.Goal.Compound{args: args}), do: numbers(args)
  defp numbers([]), do: []
  defp numbers(number), do: [number]

  # `nil`, for no bound, comes after every number.
  defp negative?(value, store), do: elem(AL.Var.Bounds.bounds_of(store, value), 1) < 0

  defp open?(value, store),
    do: match?(%AL.Var.ConstraintSet{integer: true}, AL.Var.constraint_set(store, value))

  defp least(value, store, branch) do
    {least, _most} = AL.Var.Bounds.bounds_of(store, value)
    AL.Var.unify(value, max(least || 0, 0), store, branch) || store
  end

  defp relations(%Statement{rels: rels}), do: relations(rels)
  defp relations(root = %Rel{}), do: relations([root])
  defp relations([root | _] = rels), do: Program.reached(root, rels)
  defp relations([]), do: {:error, {:no_relations, %{}}}

  defp pad(args, arity) when length(args) > arity,
    do: {:error, {:arguments_exceed_rows, %{args: length(args), rows: arity}}}

  defp pad(args, arity), do: {:ok, args ++ List.duplicate(:_, arity - length(args))}

  defp query_argument(:_), do: fresh()
  defp query_argument(name) when is_atom(name), do: var(name)
  defp query_argument(value), do: value

  defp branch(id) when id in [nil, :head], do: AL.Branch.head()
  defp branch(id), do: %AL.Branch{id: id}
  defp var(name), do: name |> Atom.to_string() |> :string.titlecase() |> AL.Var.var()
  defp fresh, do: AL.Var.var("_Tmp#{AL.Scope.fresh()}")
  defp call(name, args), do: %AL.Goal.Compound{name: name, args: args}
end
