defmodule Zkfol.Lang do
  @moduledoc """
  I translate relational clauses into data, leaving references to Elixir.

  ### Public API

  - `defrel/1,2`: declare separate clauses of a module's relation constructor.
  - `rel/1`: construct a relation from a block, with `^` inserting Elixir values.

  Calls name constructors; `each(xs, natural())` passes a relation, and `gte(10)` one with its
  first argument, so that it holds of an `x` where `10 >= x`. A head parameter `r` is called with
  `r(x)`, and it is not passed on with an argument.
  A relation's own name refers to itself unless shadowed by a head parameter.
  A program knows a relation by its name alone, so two different ones of one name are refused,
  whatever modules they are from.
  A module calls what it declares or imports, and calling a name that is both raises.
  A name that only the body of a clause has is a number of the clause's own. `^price` is the
  value of a variable of Elixir, and the bare name of one in a body raises.
  """

  alias Zkfol.Lang.{Rel, Term}

  defmacro __using__(_opts) do
    quote do
      import Zkfol.Lang, only: [defrel: 1, defrel: 2, rel: 1]
      Module.register_attribute(__MODULE__, :lang_clauses, accumulate: true)
      @before_compile Zkfol.Lang
    end
  end

  @doc "I accumulate one clause, preserving the declaration's Elixir context."
  @spec defrel(Macro.t(), keyword()) :: Macro.t()
  defmacro defrel({name, _, args}, body \\ []) do
    # Pins are values at the declaration; the nested quote retains reference syntax.
    {args, body} =
      Macro.prewalk({args, body}, fn
        {:^, meta, [expr]} ->
          {:^, meta, [{:unquote, [], [quote(do: Macro.escape(unquote(expr)))]}]}

        node ->
          node
      end)

    body = Keyword.get(body, :do, {:__block__, [], []})
    quoted = {:quote, [], [[do: clause(name, List.wrap(args), body, __CALLER__)]]}

    quote do
      @lang_clauses {unquote(name), unquote(length(List.wrap(args))), unquote(quoted),
                     Module.delete_attribute(__MODULE__, :phi),
                     Module.delete_attribute(__MODULE__, :al)}
    end
  end

  defmacro __before_compile__(env) do
    entries = env.module |> Module.get_attribute(:lang_clauses) |> Enum.reverse()

    for {name, clauses} <- Enum.group_by(entries, &elem(&1, 0)) do
      its_own!(name, Enum.map(entries, &elem(&1, 2)), env)

      quote do
        def unquote(name)() do
          %Rel{
            name: unquote(name),
            arity: unquote(arity(name, Enum.map(clauses, &elem(&1, 1)))),
            clauses: unquote(Enum.map(clauses, &elem(&1, 2))),
            phi: unquote(Macro.escape(Enum.find_value(clauses, &elem(&1, 3)))),
            al: unquote(Macro.escape(Enum.find_value(clauses, &elem(&1, 4))))
          }
        end
      end
    end
  end

  @doc "I construct the relation named by the block's clauses."
  @spec rel(keyword()) :: Macro.t()
  defmacro rel(do: block) do
    clauses = Enum.map(lines(block), &collection/1)
    [{name, _args, _body} | _] = clauses
    arity = arity(name, for({_name, args, _body} <- clauses, do: length(args)))

    clauses =
      Enum.map(clauses, fn {^name, head, body} -> clause(name, head, body, __CALLER__) end)

    quote do
      %Rel{name: unquote(name), arity: unquote(arity), clauses: unquote(clauses)}
    end
  end

  # A call by a bare name goes to the relation that the module imports. One of the module's own
  # would not be the one that is called, so its declaration raises, as Elixir does for a function.
  defp its_own!(name, clauses, env) do
    for {_kind, module} <- Macro.Env.lookup_import(env, {name, 0}),
        Enum.any?(Macro.prewalker(clauses), &match?({:/, _, [{^name, _, _}, 0]}, &1)) do
      raise(
        ArgumentError,
        "#{inspect(env.module)} declares a relation #{name} and calls #{inspect(module)}.#{name}, " <>
          "which it imports; give yours another name, or leave the other out with " <>
          "`import #{inspect(module)}, except: [#{name}: 0]`"
      )
    end
  end

  # The clauses of a relation are the ways to satisfy it, so they have the same parameters.
  defp arity(name, counts) do
    case Enum.uniq(counts) do
      [arity] ->
        arity

      several ->
        raise(
          ArgumentError,
          "the clauses of #{name} have #{Enum.join(several, " and ")} parameters, and a " <>
            "relation has one number of them"
        )
    end
  end

  defp collection({name, _, args}) do
    args = List.wrap(args)

    case Enum.split(args, -1) do
      {head, [[do: body]]} -> {name, head, body}
      _fact -> {name, args, {:__block__, [], []}}
    end
  end

  defp clause(name, head, body, env) do
    {{head, body}, _} =
      Macro.prewalk({head, body}, 0, fn
        {:_, meta, ctx}, n -> {{:"_gensym#{n}", meta, ctx}, n + 1}
        node, n -> {node, n}
      end)

    head = Enum.map(head, &term(&1, {name, %{}, []}))
    params = Map.new(Term.names(head), &{&1, true})
    outer = for var = {own, _ctx} <- Macro.Env.vars(env), not is_map_key(params, own), do: var
    clause = {head, Enum.map(lines(body), &goal(&1, {name, params, outer}))}
    Macro.escape(clause, unquote: true)
  end

  defp lines({:__block__, _, forms}), do: forms
  defp lines(form), do: [form]

  defp term({:^, _, [expr]}, _scope), do: {:unquote, [], [expr]}
  defp term({:reify, _, [inner]}, scope), do: {:reify, goal(inner, scope)}
  defp term(q, _scope) when is_integer(q), do: q
  defp term(s, scope) when is_binary(s), do: term(String.to_charlist(s), scope)

  defp term({:<<>>, _meta, parts}, scope) do
    {prefix, tail} =
      case List.pop_at(parts, -1) do
        {{:"::", _, [tail, {:array, _, _}]}, prefix} -> {prefix, term(tail, scope)}
        _closed -> {parts, nil}
      end

    Enum.reduce(Enum.reverse(prefix), tail, &{:cons, term(&1, scope), &2})
  end

  defp term([], _scope), do: nil
  defp term([{:|, _, [h, t]}], scope), do: {:cons, term(h, scope), term(t, scope)}
  defp term([h | t], scope), do: {:cons, term(h, scope), term(t, scope)}

  # A name that the head does not have is a number of the clause's own. Beside a variable of Elixir
  # that has the name too, nobody could tell which of the two the author means.
  defp term({name, _, ctx}, {relation, _params, outer}) when is_atom(name) and is_atom(ctx) do
    if {name, ctx} in outer do
      raise(
        ArgumentError,
        "#{name} in a clause of #{relation} is a variable of Elixir here; write ^#{name} for " <>
          "its value, or give the clause's own number another name"
      )
    end

    if name == :len, do: :len, else: {:var, name}
  end

  defp term({op, _, [a, b]}, scope) when op in [:+, :*],
    do: {if(op == :+, do: :add, else: :mul), term(a, scope), term(b, scope)}

  defp term({:**, _, [a, q]}, scope) when is_integer(q) and q > 0,
    do: Enum.reduce(2..q//1, term(a, scope), fn _, acc -> {:mul, acc, term(a, scope)} end)

  defp term({:**, _, [_a, exponent]}, _scope),
    do:
      raise(ArgumentError, "an exponent is a positive integer, not #{Macro.to_string(exponent)}")

  defp term({:-, _, [q]}, _scope) when is_integer(q), do: -q
  defp term({:-, _, [a]}, scope), do: {:mul, term(a, scope), -1}
  defp term({:-, _, [a, b]}, scope) when is_integer(b), do: {:add, term(a, scope), -b}
  defp term({:-, _, [a, b]}, scope), do: {:add, term(a, scope), {:mul, term(b, scope), -1}}

  # A parameter would be meant here as often as the relation that has its name.
  defp term({callee, _, args}, {relation, params, _outer})
       when is_map_key(params, callee) and is_list(args),
       do:
         raise(
           ArgumentError,
           "#{callee} is a parameter in a clause of #{relation}, and no relation is passed on " <>
             "by its name there; call the parameter in a line of its own, or give it another name"
         )

  defp term({_callee, _, args} = call, scope) when is_list(args),
    do: {:papply, reference(call, scope), Enum.map(args, &term(&1, scope))}

  defp goal({:=, _, [a, b]}, scope), do: {:eq, term(a, scope), term(b, scope)}

  defp goal({op, _, [a, b]}, scope) when op in [:<, :>, :<=, :>=, :!=] do
    name = %{:< => :lt, :> => :gt, :<= => :lte, :>= => :gte, :!= => :neq}[op]
    {:call, primitive(name), [term(a, scope), term(b, scope)]}
  end

  defp goal({{:., _, [callback]}, _, args}, scope),
    do: {:call, term(callback, scope), Enum.map(args, &term(&1, scope))}

  defp goal({callee, _, args}, {_name, params, _outer} = scope)
       when is_map_key(params, callee) and is_list(args),
       do: {:call, {:var, callee}, Enum.map(args, &term(&1, scope))}

  defp goal({_callee, _, args} = call, scope) when is_list(args),
    do: {:call, reference(call, scope), Enum.map(args, &term(&1, scope))}

  defp goal(form, _scope),
    do: raise(ArgumentError, "a goal is an equation or a call, not #{Macro.to_string(form)}")

  defp primitive(name), do: reference({{:., [], [Zkfol.Prims, name]}, [], []}, {nil, %{}, []})
  defp reference({self, _, _args}, {self, _params, _outer}), do: self

  defp reference({callee, meta, _args}, _scope) do
    target = {callee, Keyword.put(meta, :no_parens, true), if(is_atom(callee), do: nil, else: [])}
    {:unquote, [], [{:&, [], [{:/, [], [target, 0]}]}]}
  end
end
