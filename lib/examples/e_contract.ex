defmodule Examples.EContract do
  @moduledoc """
  I am the contract's evidence: a rule that sees the transaction spending it, the bytes
  a node is handed, and what each clause leaves the spender free to choose.
  """

  use ExExample
  use Zkfol.Lang

  import Bitwise
  import ExUnit.Assertions

  alias Zkfol.Context
  alias Zkfol.Contract
  alias Zkfol.Interpretation
  alias Zkfol.Lang.Rel
  alias Zkfol.Pipeline
  alias Zkfol.Refusal
  alias Zkfol.Semantics
  alias Zkfol.Statement

  @cap 1_000_000_000_000
  @floor 10_000_000
  @period 720

  # What the box of `a_box_that_moves_whole/0` holds: one coin.
  @held 1_000_000_000

  # What the curve's generator is known by as a key: the Blake2b256 of its
  # pay-to-public-key script. Its secret is 1, so a node's tests can sign for it.
  @signer Base.decode16!("0F6B39A5B637A8403F03714361C319298C406D2100ED836F413CD9E4C98A996E")

  # Stand-ins for three Blake2b256 digests, as the eight words a node splits one into.
  @payee for k <- 1..8, do: 0x9000_0000 + k * 7919
  @script for k <- 1..8, do: 0x1000_0000 + k
  @box for k <- 1..8, do: 0x2000_0000 + k

  @doc """
  I am the vesting rule: nobody signs, and the money goes to `payee` or back in the box.

  A spend continues or closes, and either way not before the height the box's register
  names. Continuing pays exactly `cap` to `payee` and puts the remainder back under
  this same script with the height moved on a `period`. Closing pays everything. Each
  payment carries the id of the box it answers to, so one payment cannot answer to two
  boxes.

  Which of the two a box does is its value's to say, never the spender's. A box that
  would leave at least `floor` behind continues, and one holding less than `cap + floor`
  closes. Without the floor a box holding a little more than `cap` could do neither:
  the remainder would be under the least a box may hold, and closing was for `cap` or
  less. So `floor` is set above the most that least can be, every remainder is a box
  that can be spent in its turn, and the last payment alone is not exactly `cap`: it is
  over or under by less than `floor`.

  The amounts are past a word, so `v < cap + floor` cannot be a guard: a guard's slack
  is one 32 bit lookup. `mod/4` is the comparison that reaches. It holds only when its
  first argument is a quotient word and a remainder word, which is `0 <= e < 2^64`.

  A digest is eight parameters, and saying two of them agree is eight equations. The
  surface has no word for that, so those are appended as the goals they are.
  """
  @spec vesting(pos_integer(), pos_integer(), pos_integer(), [non_neg_integer()]) :: Rel.t()
  def vesting(cap, floor, period, payee) do
    scalars =
      rel :vest do
        vest(h, v, nx, av, anx, bv) do
          h >= nx
          bv = ^cap
          v = av + bv
          _ = mod(av - ^floor, 4_294_967_296)
          anx = nx + ^period
        end

        vest(h, v, nx, av, anx, bv) do
          h >= nx
          _ = mod(^(cap + floor - 1) - v, 4_294_967_296)
          av = v
        end
      end

    [{_scalars, continues}, {_same, closes}] = scalars.clauses
    head = for {name, _fact} <- bindings(), do: {:var, name}

    %{
      scalars
      | arity: length(head),
        clauses: [
          {head, continues ++ same(:a, :s) ++ same(:b, payee) ++ same(:u, :i)},
          {head, closes ++ same(:a, payee) ++ same(:t, :i)}
        ]
    }
  end

  @doc """
  I am what the node fills each parameter of `vesting/4` with, in the head's order.

  `s`, `i`, `v` and `nx` are the box being spent: its script, id, value and the height
  in its register. Output 0 is the remainder when continuing and the payment when
  closing, so its register is read both ways: as the next height `anx`, and as the tag
  `t`. A register holds one type, and the one a clause does not mean reads zero.
  """
  @spec bindings() :: [Contract.binding()]
  def bindings do
    [h: {:creation, {:output, 0}}, v: {:value, :self}, nx: {:reg_long, :self, 4, 0}] ++
      digest(:s, &{:script, :self, &1}) ++
      digest(:i, &{:box_id, :self, &1}) ++
      [av: {:value, {:output, 0}}, anx: {:reg_long, {:output, 0}, 4, 0}] ++
      digest(:a, &{:script, {:output, 0}, &1}) ++
      digest(:t, &{:reg_word, {:output, 0}, 4, &1}) ++
      [bv: {:value, {:output, 1}}] ++
      digest(:b, &{:script, {:output, 1}, &1}) ++
      digest(:u, &{:reg_word, {:output, 1}, 4, &1})
  end

  @doc "I am a transaction continuing a box of `v`: the facts a node would derive from it."
  @spec continuing(pos_integer(), pos_integer(), pos_integer()) :: [non_neg_integer()]
  def continuing(h, v, nx) do
    [h, v, nx] ++
      @script ++
      @box ++ [v - @cap, nx + @period] ++ @script ++ zeros() ++ [@cap] ++ @payee ++ @box
  end

  @doc "I am a transaction closing a box of `v`; there is no second output, so it reads zero."
  @spec closing(pos_integer(), pos_integer(), pos_integer()) :: [non_neg_integer()]
  def closing(h, v, nx) do
    [h, v, nx] ++ @script ++ @box ++ [v, 0] ++ @payee ++ @box ++ [0] ++ zeros() ++ zeros()
  end

  @doc """
  I am the smallest contract worth the name: a box whose whole value moves to output 0.

  Two facts and the presence, and no hash among them, so the node's tests can make a
  real transaction these facts are true of and spend a real box under this rule. A
  transaction that moves one nanocoin less is another context, and nothing derives it.
  """
  @spec a_box_that_moves_whole() :: Contract.t()
  example a_box_that_moves_whole do
    whole =
      rel :whole do
        whole(v, av) do
          av = v
        end
      end

    moved = fn av ->
      Pipeline.run(Pipeline.default(), %Statement{rels: [whole], args: [@held, av]})
    end

    assert {:ok, statement, _trace} = moved.(@held)
    assert {:error, Zkfol.Witness, {:no_answer, %{relation: :whole}}, _trace} = moved.(@held - 1)

    {:ok, contract} = Contract.build(statement, v: {:value, :self}, av: {:value, {:output, 0}})

    assert contract.facts == [
             {:one, 1},
             {{:value, :self}, @held},
             {{:value, {:output, 0}}, @held}
           ]

    contract
  end

  @doc """
  I am a box only its key moves: the whole value to output 0, and a signature.

  The fact `s` is 1 when the key signed the spending transaction, and the rule says it
  must be, so nothing derives the spend nobody signed. Which key is the descriptor's
  to say and not the rule's: handed a register to read the key from, the same rule
  bytes lock a box whose owner is whoever its creator wrote there, under another
  commitment.
  """
  @spec a_box_only_its_key_moves() :: [Contract.t()]
  example a_box_only_its_key_moves do
    owned =
      rel :owned do
        owned(v, av, s) do
          av = v
          s = 1
        end
      end

    moved = fn s ->
      Pipeline.run(Pipeline.default(), %Statement{rels: [owned], args: [@held, @held, s]})
    end

    assert {:ok, statement, _trace} = moved.(1)
    assert {:error, Zkfol.Witness, {:no_answer, %{relation: :owned}}, _trace} = moved.(0)

    value = [v: {:value, :self}, av: {:value, {:output, 0}}]
    {:ok, named} = Contract.build(statement, value ++ [s: {:signed, @signer}])
    {:ok, by_register} = Contract.build(statement, value ++ [s: {:signed_by, :self, 4}])

    assert List.last(named.facts) == {{:signed, @signer}, 1}
    assert List.last(by_register.facts) == {{:signed_by, :self, 4}, 1}
    assert named.rule == by_register.rule
    assert named.commitment != by_register.commitment
    [named, by_register]
  end

  @doc """
  I am a signature a rule asks about and does not always need.

  The box moves whole when its key signs, and once output 0 is dated at height 100 it
  moves whoever sends it. The second clause does not read `s`, and the node writes it
  all the same: 0 for a spend nobody signed, and that is the statement the proof is
  made at. So whether a key signed is part of what was proved, wanted or not, and a
  proof made for the unsigned spend is not one for the same spend signed.
  """
  @spec a_signature_asked_about_is_not_always_needed() :: [Contract.t()]
  example a_signature_asked_about_is_not_always_needed do
    late =
      rel :late do
        late(v, av, s, h) do
          av = v
          s = 1
        end

        late(v, av, s, h) do
          av = v
          h >= 100
        end
      end

    assert {:error, Zkfol.Witness, {:no_answer, %{relation: :late}}, _trace} =
             solve(late, [@held, @held, 0, 99])

    spends =
      for context <- [[@held, @held, 1, 99], [@held, @held, 0, 100]] do
        {:ok, contract} =
          Contract.build(solved(late, context),
            v: {:value, :self},
            av: {:value, {:output, 0}},
            s: {:signed, @signer},
            h: {:creation, {:output, 0}}
          )

        assert Keyword.values(contract.facts) == [1 | context]
        contract
      end

    assert [_one] = Enum.uniq_by(spends, &{&1.commitment, &1.rule, &1.descriptor})
    spends
  end

  @doc """
  I am a contract spend, checked the way a node will check one.

  The node holds the rule, the descriptor and a transaction. It hashes the first two
  into the commitment, derives the facts, and writes each at every cell of its column
  after the rule: that is the statement, and nothing of it is the spender's word. Both
  are redone here from the parts alone, so what `Zkfol.Contract.build/3` returns is
  shown to be what a node can rebuild.
  """
  @spec a_contract_is_a_rule_and_its_facts() :: Contract.t()
  example a_contract_is_a_rule_and_its_facts do
    context = continuing(1000, 5 * @cap, 900)
    {:ok, contract} = Contract.build(solved(context), bindings())

    assert contract.commitment ==
             :crypto.hash(:sha256, [
               "ZKFC",
               1,
               <<byte_size(contract.rule)::32>>,
               contract.rule,
               contract.descriptor
             ])

    {facts, values} = Enum.unzip(contract.facts)
    assert facts == [:one | Keyword.values(bindings())]
    assert values == [1 | context]
    assert {:ok, contract.descriptor} == Context.descriptor(facts)
    assert byte_size(contract.descriptor) == 293

    <<"ZKFS", 1, num_vars::32, _num_cols::32, num_public::32, _spec::binary>> = contract.rule
    assert num_public == length(values)

    assert contract.statement ==
             contract.rule <>
               for(value <- values, _cell <- 1..(1 <<< num_vars), into: <<>>, do: <<value::64>>)

    contract
  end

  @doc """
  I am three spends of one box's rule: two continuing at different heights and values,
  one closing.

  A box is created before any of its spends exists, so the commitment cannot depend on
  one. The rule and descriptor come out byte for byte the same whichever clause a spend
  goes down and whatever the transaction holds; only the facts and the proof move. The
  two clauses between them tell every pair of columns apart, so the facts standing in
  the head's order down both is the descriptor's order checked, not assumed.
  """
  @spec one_commitment_opens_every_spend() :: [Contract.t()]
  example one_commitment_opens_every_spend do
    spends =
      for context <- [
            continuing(1000, 5 * @cap, 900),
            continuing(1800, 4 * @cap, 1620),
            closing(9000, 600_000_000_000, 2340)
          ] do
        {:ok, contract} = Contract.build(solved(context), bindings())
        assert Keyword.values(contract.facts) == [1 | context]
        contract
      end

    assert [_one] = Enum.uniq_by(spends, &{&1.commitment, &1.rule, &1.descriptor})
    assert length(Enum.uniq_by(spends, & &1.statement)) == 3
    spends
  end

  @doc """
  I am what each clause leaves to the spender: every fact moved up by one, on its own,
  and the moves the oracle still believes.

  Both spends stand exactly at the height the register names. The height itself still
  moves, down either clause, because not before a height means any height at or past
  it. Everything else that moves is a fact the clause does not read: continuing, the
  tag of output 0, which is the remainder and answers to nobody; closing, the box's
  own script and all of output 1, because it pays through output 0 and leaves no
  remainder. The amounts, where the money goes and which box a payment answers to are
  held down both.
  """
  @spec a_clause_leaves_only_what_it_does_not_read() :: %{atom() => [atom()]}
  example a_clause_leaves_only_what_it_does_not_read do
    free = %{
      continuing: freed(continuing(900, 5 * @cap, 900)),
      closing: freed(closing(2340, 600_000_000_000, 2340))
    }

    assert free.continuing == [:h | words(:t)]
    assert free.closing == [:h] ++ words(:s) ++ [:anx, :bv] ++ words(:b) ++ words(:u)
    free
  end

  @doc """
  I am the rule's inequalities at their edges: at the height and one short of it, and
  on either side of `cap + floor`, where a box stops continuing and starts closing.

  One below it the box closes and does not continue; at it the box continues, leaving
  exactly the floor, and does not close. The amounts are compared across far more than
  2^32 both ways, so what refuses is `mod/4` and not a slack that happened to fit a word.
  """
  @spec the_inequalities_hold_at_their_edges() :: Refusal.t()
  example the_inequalities_hold_at_their_edges do
    for context <- [
          continuing(900, 5 * @cap, 900),
          continuing(1000, @cap + @floor, 900),
          closing(9000, @cap + @floor - 1, 2340),
          closing(9000, 1, 2340)
        ] do
      assert {:ok, _spends, _trace} = solve(context)
    end

    assert [refusal] =
             Enum.uniq(
               for context <- [
                     continuing(899, 5 * @cap, 900),
                     closing(2339, @cap, 2340),
                     continuing(1000, @cap + @floor - 1, 900),
                     closing(9000, @cap + @floor, 2340),
                     closing(9000, 3 * @cap, 2340)
                   ] do
                 assert {:error, Zkfol.Witness, refusal, _trace} = solve(context)
                 refusal
               end
             )

    assert {:no_answer, %{relation: :vest}} = refusal
    refusal
  end

  @doc """
  I am why the node writes the presence and the prover does not.

  A rule's clauses stand behind its presence: where that cell is zero the relation is
  not claimed at all, and the predicate holds over any facts whatever, a payment of
  the whole box to anyone among them. Left to the prover it is whatever the prover
  says. A contract opens it first and binds it to `:one`, bindings or no bindings, so
  the statement a node assembles always claims the rule.
  """
  @spec a_rule_absent_holds_for_anything() :: Contract.t()
  example a_rule_absent_holds_for_anything do
    statement = solved(continuing(1000, 5 * @cap, 900))
    pred = Statement.pred(statement)
    {:ok, opened} = Statement.opened(statement, [:bv])
    [{"vest.bv", paid, 1}, {"in", presence, 1}] = Statement.claims(opened)

    stolen = moved(Statement.witness(statement), paid, 5 * @cap)
    refute Semantics.valid?(pred, stolen)
    assert Semantics.valid?(pred, moved(stolen, presence, 0))

    {:ok, blind} = Contract.build(statement, [])
    assert blind.facts == [one: 1]
    blind
  end

  @doc """
  I am the bindings a contract is not built from, each refused by name.

  A fact nothing reads, a parameter bound twice, and a fact the node has no entry for:
  each would be a box that locks something other than what its author wrote.
  """
  @spec a_binding_is_refused_by_name() :: [Refusal.t()]
  example a_binding_is_refused_by_name do
    statement = solved(continuing(1000, 5 * @cap, 900))
    unread = {:value, {:output, 2}}

    {:ok, loose, _trace} =
      Pipeline.run(Pipeline.default(), %Statement{
        rels: [
          rel :loose do
            loose(v, w) do
              v > 0
            end
          end
        ],
        args: [7, 9]
      })

    refusals = [
      Contract.build(loose, v: {:value, :self}, w: unread),
      Contract.build(statement, bindings() ++ [v: {:value, {:input, 1}}]),
      Contract.build(statement, Keyword.replace!(bindings(), :s1, {:script, :self, 8}))
    ]

    assert [
             error: {:fact_unread, %{claim: "loose.w", fact: ^unread}},
             error: {:binding_not_one_cell, %{bindings: 55}},
             error: {:not_a_fact, %{fact: {:script, :self, 8}}}
           ] = refusals

    Keyword.values(refusals)
  end

  @doc """
  I am a rule that walks, refused at its length.

  A recurrence stands its facts along the trace, one column to a step, and a node has
  one number to fill a whole column with. So a contract's trace is one column, and the
  witness of anything longer is turned away by the declaration, as any witness of the
  wrong length is.
  """
  @spec a_rule_that_walks_is_refused() :: Refusal.t()
  example a_rule_that_walks_is_refused do
    sum =
      rel :sum do
        sum(0, 0)

        sum(n, s) do
          n > 0
          sum(n - 1, t)
          s = t + n
        end
      end

    {:ok, walked, _trace} =
      Pipeline.run(Pipeline.default(), %Statement{rels: [sum], args: [3, 6]})

    assert {:error, refusal = {:witness_length_not_declared, %{declared: 1, witness: 4}}} =
             Contract.build(walked, s: {:value, :self})

    refusal
  end

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  # A rule at a context: the vesting rule unless another is handed over.
  @spec solve(Rel.t(), [non_neg_integer()]) ::
          {:ok, Statement.t(), list()} | {:error, module(), Refusal.t(), list()}
  defp solve(rule \\ vesting(@cap, @floor, @period, @payee), context),
    do: Pipeline.run(Pipeline.default(), %Statement{rels: [rule], args: context})

  @spec solved(Rel.t(), [non_neg_integer()]) :: Statement.t()
  defp solved(rule \\ vesting(@cap, @floor, @period, @payee), context) do
    {:ok, statement, _trace} = solve(rule, context)
    statement
  end

  # The parameters whose fact, moved up by one with nothing else touched, the predicate
  # still holds for: the ones the clause this context goes down does not read.
  @spec freed([non_neg_integer()]) :: [atom()]
  defp freed(context) do
    statement = solved(context)
    pred = Statement.pred(statement)
    witness = Statement.witness(statement)
    {:ok, opened} = Statement.opened(statement, Keyword.keys(bindings()))

    for {"vest." <> name, row, 1} <- Statement.claims(opened),
        Semantics.valid?(pred, moved(witness, row, Interpretation.at(witness, row, 1) + 1)),
        do: String.to_existing_atom(name)
  end

  @spec moved(Interpretation.t(), pos_integer(), integer()) :: Interpretation.t()
  defp moved(witness, row, to) do
    witness |> Interpretation.rows() |> List.replace_at(row - 1, [to]) |> Interpretation.new()
  end

  @spec words(atom()) :: [atom()]
  defp words(name), do: for(k <- 1..8, do: :"#{name}#{k}")

  @spec digest(atom(), (Context.word() -> Context.fact())) :: [Contract.binding()]
  defp digest(name, fact), do: Enum.zip(words(name), Enum.map(0..7, fact))

  @spec zeros() :: [0]
  defp zeros, do: List.duplicate(0, 8)

  # Two digests agreeing, word for word; one of them may be the words themselves.
  @spec same(atom(), atom() | [non_neg_integer()]) :: [Zkfol.Lang.Term.goal()]
  defp same(name, held) when is_atom(held),
    do: same(name, for(word <- words(held), do: {:var, word}))

  defp same(name, held),
    do: for({word, value} <- Enum.zip(words(name), held), do: {:eq, {:var, word}, value})
end
