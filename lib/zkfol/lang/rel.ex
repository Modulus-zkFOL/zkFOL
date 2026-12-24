defmodule Zkfol.Lang.Rel do
  @moduledoc """
  I am a named relation: clauses of one head shape.

  ### Public API

  - `called/2`: the relation a call names, with an argument for each parameter.
  - `name/1`: read a call target's name, leaving variable targets unchanged.
  - `compares?/1`: whether AL has the relation itself, for sums as they are.
  """

  use TypedStruct

  typedstruct enforce: true do
    field(:name, atom())
    field(:arity, non_neg_integer())
    field(:clauses, [{[term()], [term()]}])
    # `phi` specializes lowering. `al` posts an additional constraint, AL source over the
    # parameters capitalised; a `:definition` can also replace the clauses when asking for
    # answers without a source derivation.
    field(:phi, {module(), atom()} | nil, default: nil, enforce: false)
    field(:al, String.t() | {:definition, String.t()} | nil, default: nil, enforce: false)
  end

  @doc "I am the relation that a call names, and refuse one without an argument for each parameter."
  @spec called(t(), non_neg_integer()) :: t()
  def called(rel = %__MODULE__{arity: arity}, arity), do: rel

  def called(%__MODULE__{name: name, arity: arity}, arguments) do
    detail = %{relation: name, parameters: arity, arguments: arguments}
    throw({:refused, {:arity_mismatch, detail}})
  end

  @doc "I read a constructor's relation name, or retain a self name or variable target."
  @spec name(Zkfol.Lang.Term.name() | {:var, atom()}) :: atom() | {:var, atom()}
  def name(ref) when is_function(ref, 0), do: ref.().name
  def name(name), do: name

  @doc """
  I say whether AL has the relation itself, as it has the comparisons. Such a relation takes the
  sums it is handed as they are, over the integers. A number of any other relation is a natural.
  """
  @spec compares?(t()) :: boolean()
  def compares?(%__MODULE__{al: al}), do: is_binary(al)
end
