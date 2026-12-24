defmodule Examples.ELang do
  @moduledoc "I show what the names in a relation stand for, and which of them are refused."

  use ExExample
  use Zkfol

  import ExUnit.Assertions

  alias Zkfol.Al
  alias Zkfol.Lang.Rel
  alias Zkfol.Phi
  alias Zkfol.Program
  alias Zkfol.Refusal

  defmodule Owner do
    @moduledoc "I am what an owner may do."
    use Zkfol

    defrel may(signed, _height), do: signed = 1
    defrel whole(value, out), do: out = value

    defrel open(value, out, signed) do
      whole(value, out)
      signed = 1
    end
  end

  defmodule Heir do
    @moduledoc "I am what an heir may do, from height 1,000 on."
    use Zkfol

    defrel may(signed, height) do
      signed = 1
      height >= 1_000
    end

    defrel whole(value, out), do: out = value
  end

  defmodule Window do
    @moduledoc "I have a relation of my own that the library has a name for too."
    use Zkfol
    import Zkfol.FOL, except: [between: 0]

    defrel between(x, low, high) do
      x >= low
      x <= high
    end

    defrel open(height), do: between(height, 10, 20)
  end

  defrel will(value, out, owner, _heir, height) do
    out = value
    Owner.may(owner, height)
  end

  defrel will(value, out, _owner, heir, height) do
    out = value
    Heir.may(heir, height)
  end

  defrel open(value, out, signed, height) do
    Owner.open(value, out, signed)
    height >= 100
  end

  @doc """
  A program knows a relation by its name alone, so it has one for each name. Helpers of two
  modules may have one name, or a helper that of the rule. Or a relation has the name of one that
  a sign calls, as `<` calls `lt`. The solver and the compiler refuse all of these by the name.
  """
  @spec one_relation_for_a_name() :: [Refusal.t()]
  example one_relation_for_a_name do
    below =
      rel do
        lt(value, most) do
          value - 5 < most
        end
      end

    for {relation, args, name, modules} <- [
          {will(), [9, 9, 1, 0, 5], :may, [Heir, Owner]},
          {open(), [9, 9, 1, 100], :open, [Owner]},
          {below, [3, 5], :lt, [Zkfol.Prims]}
        ] do
      refusal = {:relation_named_twice, %{relation: name, modules: modules}}
      assert {:error, ^refusal} = Phi.compile(relation)
      assert {:error, ^refusal} = Al.derived(relation, args)
      assert {:error, ^refusal} = Zkfol.eval(relation, args)
      refusal
    end
  end

  defrel moved(value, out) do
    Owner.whole(value, out)
    Heir.whole(value, out)
  end

  @doc """
  Two modules may have a relation to the letter, and that is one relation. A definition handed in
  beside the root stands for the one of its name. Neither it nor a second definition of that name
  settles which of two different relations is meant.
  """
  @spec the_relation_of_a_name() :: [Rel.t()]
  example the_relation_of_a_name do
    assert {:ok, [_moved, whole]} = Program.reached(moved(), [])
    assert whole == Owner.whole()

    handed =
      rel do
        whole(value, out) do
          out = value
          out > 0
        end
      end

    assert {:ok, [_moved, ^handed | _gt]} = Program.reached(moved(), [moved(), handed])

    for {root, rels} <- [
          {moved(), [handed, Owner.whole()]},
          {moved(), [%{moved() | clauses: []}]},
          {will(), [Owner.may()]}
        ],
        do: assert({:error, {:relation_named_twice, _names}} = Program.reached(root, rels))

    [whole, handed]
  end

  @doc """
  A module that declares a relation and imports another of its name does not call either by the
  bare name, as Elixir has it for a function. The import can leave the name out. A name that the
  module does not call may be both.
  """
  @spec a_name_declared_and_imported() :: String.t()
  example a_name_declared_and_imported do
    declared = fn line ->
      module =
        quote do
          defmodule Both do
            use Zkfol
            defrel open(height), do: unquote(line)
            defrel between(x, _low, high), do: x <= high
          end
        end

      Code.eval_quoted(module, [], __ENV__)
    end

    calls = quote(do: between(height, 10, 20))
    raised = assert_raise ArgumentError, fn -> declared.(calls) end
    assert raised.message =~ "declares a relation between and calls Zkfol.FOL.between"
    assert {{:module, _both, _code, _}, _variables} = declared.(quote(do: height <= 20))

    assert {:ok, _derivation} = Al.derived(Window.open(), [15])
    assert {:error, {:no_answer, _}} = Al.derived(Window.open(), [21])
    raised.message
  end

  @doc """
  A parameter that holds a relation is called by its name. Handed on with an argument, the name
  could as well be that of a relation, so it raises where the clause has it for a parameter.
  """
  @spec a_parameter_handed_on() :: String.t()
  example a_parameter_handed_on do
    declared = fn head ->
      module =
        quote do
          defmodule Capped do
            use Zkfol
            defrel cap(k, x), do: x <= k

            defrel all_in(unquote(head), xs) do
              each(xs, cap(5))
            end
          end
        end

      Code.eval_quoted(module, [], __ENV__)
    end

    raised = assert_raise ArgumentError, fn -> declared.(quote(do: cap)) end
    assert raised.message =~ "cap is a parameter in a clause of all_in"
    assert {{:module, _capped, _code, _}, _variables} = declared.(quote(do: _limit))
    raised.message
  end

  @doc """
  The value of a variable stands in a clause as `^price`. The bare name would be a number of the
  clause's own, so it raises in the shell, in a module and in a function.
  """
  @spec a_variable_and_its_value() :: [String.t()]
  example a_variable_and_its_value do
    declared = fn price ->
      shell =
        quote do
          rel do
            sale(value, out, paid) do
              paid >= unquote(price)
              value = out + unquote(price)
            end
          end
        end

      module =
        quote do
          defmodule Named do
            use Zkfol
            price = 5
            defrel sale(paid), do: paid >= unquote(price)
          end
        end

      function =
        quote do
          defmodule Made do
            use Zkfol
            def sale(price), do: unquote(shell)
          end
        end

      [shell, module, function]
    end

    eval = &Code.eval_quoted(&1, [{{:price, __MODULE__}, 5}], __ENV__)

    messages =
      for bare <- declared.(quote(do: price)) do
        raised = assert_raise ArgumentError, fn -> eval.(bare) end
        assert raised.message =~ "price in a clause of sale is a variable of Elixir here"
        raised.message
      end

    [{sale, _variables} | _modules] = Enum.map(declared.(quote(do: ^price)), eval)
    assert {:ok, _derivation} = Al.derived(sale, [9, 4, 5])
    assert {:error, {:no_answer, _}} = Al.derived(sale, [9, 5, 4])
    messages
  end
end
