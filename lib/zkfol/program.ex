defmodule Zkfol.Program do
  @moduledoc """
  I collect referenced definitions for the backends and identify their recursive members.

  ### Public API

  - `reached/2`: collect a root's dependencies, one for a name, without changing their clauses.
  - `recursive/1`: identify the members of call cycles in a collected program.
  """

  alias Zkfol.Lang.{Rel, Term}
  alias Zkfol.Refusal

  @doc """
  I collect each definition once. A program knows a relation by its name alone, so two different
  ones of one name are refused. A definition handed in as one of `rels` stands for the relation
  of its name that a constructor makes.
  """
  @spec reached(Rel.t(), [Rel.t()]) :: {:ok, [Rel.t()]} | {:error, Refusal.t()}
  def reached(root, rels) do
    program = collect([root], [root | rels], %{})
    scope = Map.new(program, &{&1.name, &1})

    # A relation that is passed on carries some of its arguments, and is called with the rest.
    for rel <- program,
        {tag, ref, given} <- references(rel),
        called = scope[Rel.name(ref)],
        tag == :call or given > called.arity,
        do: Rel.called(called, given)

    {:ok, program}
  catch
    {:refused, reason} -> {:error, reason}
  end

  defp collect([], _rels, _known), do: []

  # Two constructors make the same relation where what they make is equal: the same clauses to
  # the letter, with the same constructors called in them, and the same `phi` and `al`.
  defp collect([made = %Rel{name: name} | queue], rels, known) when is_map_key(known, name) do
    if made != known[name], do: throw({:refused, named_twice(name, Map.values(known))})
    collect(queue, rels, known)
  end

  defp collect([made = %Rel{name: name} | queue], rels, known) do
    known = Map.put(known, name, made)
    rel = standing(made, rels)
    called = for {_tag, ref, _given} <- references(rel), do: definition(ref, rels, known)
    [rel | collect(queue ++ called, rels, known)]
  end

  defp standing(made = %Rel{name: name}, rels) do
    case for(rel = %Rel{name: ^name} <- rels, uniq: true, do: rel) do
      [] -> made
      [rel] -> rel
      _several -> throw({:refused, named_twice(name, rels)})
    end
  end

  defp definition(ref, _rels, _known) when is_function(ref, 0), do: ref.()

  defp definition(name, rels, known) do
    known[name] || Enum.find(rels, &(&1.name == name)) ||
      throw({:refused, {:relation_not_in_scope, %{relation: name}}})
  end

  # I refuse a name that two relations have, with the modules that calls of it go to.
  defp named_twice(name, rels) do
    modules =
      for rel <- rels,
          {_tag, ref, _given} <- references(rel),
          is_function(ref) and Rel.name(ref) == name,
          {:module, module} = Function.info(ref, :module),
          uniq: true,
          do: module

    {:relation_named_twice, %{relation: name, modules: Enum.sort(modules)}}
  end

  @doc "I return relations on a call cycle, including cycles through passed relations."
  @spec recursive([Rel.t()]) :: MapSet.t(atom())
  def recursive(rels) do
    graph = :digraph.new()

    try do
      for rel <- rels, do: :digraph.add_vertex(graph, rel.name)

      for rel <- rels,
          {_tag, ref, _given} <- references(rel),
          callee = Rel.name(ref),
          :digraph.vertex(graph, callee) != false,
          do: :digraph.add_edge(graph, rel.name, callee)

      graph |> :digraph_utils.cyclic_strong_components() |> List.flatten() |> MapSet.new()
    after
      :digraph.delete(graph)
    end
  end

  defp references(%Rel{clauses: clauses}) do
    clauses
    |> Enum.flat_map(fn {head, body} -> head ++ body end)
    |> Term.reduce([], fn
      {tag, ref, args}, refs when tag in [:call, :papply] and not is_tuple(ref) ->
        [{tag, ref, length(args)} | refs]

      _node, refs ->
        refs
    end)
    |> Enum.reverse()
    |> Enum.uniq()
  end
end
