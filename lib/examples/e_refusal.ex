defmodule Examples.ERefusal do
  @moduledoc "I am the index's evidence: every reason it knows reads out as prose."

  use ExExample

  import ExUnit.Assertions

  alias Zkfol.Refusal

  @spec every_reason_reads_as_prose() :: [String.t()]
  example every_reason_reads_as_prose do
    said = for refusal <- detailed(), do: Refusal.message(refusal)

    assert Enum.sort(Refusal.reasons()) ==
             detailed() |> Enum.map(&elem(&1, 0)) |> Enum.uniq() |> Enum.sort()

    assert Enum.all?(said, &(is_binary(&1) and &1 != ""))
    said
  end

  @doc "A refusal stops mapping before later elements can be visited."
  @spec mapping_stops_at_first_refusal() :: Refusal.t()
  example mapping_stops_at_first_refusal do
    refusal = {:no_answer, %{}}
    parent = self()

    assert {:error, ^refusal} =
             Refusal.map([1, 2, 3], fn value ->
               send(parent, {:visited, value})

               if value == 2 do
                 {:error, refusal}
               else
                 {:ok, value * 10}
               end
             end)

    assert_received {:visited, 1}
    assert_received {:visited, 2}
    refute_received {:visited, 3}
    refusal
  end

  @doc "One refusal per clause of the index, detailed as its producer details it."
  @spec detailed() :: [Refusal.t()]
  def detailed do
    [
      {:arguments_exceed_rows, %{args: 3, rows: 2}},
      {:arity_mismatch, %{relation: :fib, parameters: 2, arguments: 3}},
      {:beyond_the_rows, %{relation: :fib}},
      {:beyond_the_rows, %{sequence: :xs}},
      {:binding_not_one_cell, %{bindings: 2, opened: ["vest.v"]}},
      {:claim_outside_witness, %{claim: "fib.v", row: 9, column: 1}},
      {:constant_exceeds_cell, %{constant: Integer.pow(2, 63)}},
      {:fact_count_outside_descriptor, %{facts: 0, most: 255}},
      {:fact_unread, %{claim: "vest.v", fact: {:value, :self}}},
      {:field_too_narrow, %{said: "an atom can pass the field's modulus"}},
      {:head_not_a_column, %{head: {:add, 1, 1}}},
      {:heap_exhausted, %{said: "the derivation exceeded 256000000 heap words"}},
      {:natural_exceeds_bound, %{value: Integer.pow(2, 62), bits: 62}},
      {:no_answer, %{relation: :fib}},
      {:no_answer, %{}},
      {:no_relations, %{}},
      {:not_a_fact, %{fact: {:script, :self, 8}}},
      {:not_a_recurrence, %{relation: :fib}},
      {:not_a_relation, %{called: :paid}},
      {:number_left_open, %{relation: :square, names: [:x]}},
      {:obligation_reified, %{obligation: :natural}},
      {:pointer_row_outside_matrix, %{row: 9}},
      {:precedes_base_case, %{n: 0, base: 1}},
      {:prover_died, %{}},
      {:prover_failed, %{said: "the prover panicked"}},
      {:prover_not_built, %{prover: :halo2}},
      {:prover_timeout, %{intent: 7}},
      {:publicity_is_the_acts, %{claims: [{"fib.v", 1, 8}]}},
      {:not_solved, %{stage: Zkfol.Derivation}},
      {:read_row_claimed, %{row: 1}},
      {:read_row_outside_witness, %{row: 9}},
      {:relation_named_twice, %{relation: :lte, modules: [Zkfol.Prims]}},
      {:relation_not_in_scope, %{relation: :nowhere}},
      {:residue, %{answer: [1, {:var, :x}]}},
      {:selection_changes_claim, %{claim: "accepts.cells", row: 2, column: 1}},
      {:selection_outside_trace, %{cell: {:cell, 2}, column: 9}},
      {:security_out_of_reach, %{said: "99 proven bits, not 100"}},
      {:send_failed, %{reason: :nope}},
      {:shape_not_taken, %{shape: :split, takes: :summed}},
      {:statement_too_large, %{said: "the statement needs 512 rows, the limit is 256"}},
      {:statement_unread, %{said: "the bytes end inside the program"}},
      {:unbound_variable, %{variable: :v}},
      {:unbound_variable, %{goals: [{:call, :nth, [1, {:var, :xs}, {:var, :v}]}]}},
      {:unliftable_term, %{term: {:papply, :f, []}}},
      {:unresolved_within_budget, %{reductions: 100_000}},
      {:value_exceeds_cell, %{value: Integer.pow(2, 7040)}},
      {:value_exceeds_statement, %{value: Integer.pow(2, 62)}},
      {:verifier_rejected, %{said: "verifier failed: ProofRejected"}},
      {:witness_length_not_declared, %{declared: 16, witness: 5}},
      {:witness_refused, %{said: "a root is not zero at row 3"}},
      {:witness_unsatisfies_schedule, %{column: 3}},
      {:witness_value_negative, %{value: -1}}
    ]
  end
end
