defmodule Examples.EContract do
  @moduledoc """
  I am the contract's evidence: a rule that sees the transaction spending it, the bytes
  a node is handed, and what each clause leaves the spender free to choose.
  """

  use ExExample
  use Zkfol.Lang

  import Bitwise
  import ExUnit.Assertions
  import Zkfol.Prims, only: [mod: 0]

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

  # The escrow a node's tests build and spend. Its buyer is `@signer`; its seller is the
  # key whose secret is 2; `@escrowed` is the id of the box; `@timeout` is the height in
  # its register. An id is a hash over a box's whole serialization, so it is the node's
  # to say: its `EscrowSpec` holds the facts here against the box it builds.
  @seller Base.decode16!("58AE754290F345EC57867441C69045725A019A75B681DDB91C0126BF5B33F034")
  @escrowed Base.decode16!("360A1606C5362B1DD91D8E25C102910E7C55886ECE41E8A289CEA42B686634AB")
  @timeout 1000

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
      rel do
        vest(h, v, nx, av, anx, bv) do
          h >= nx
          bv = ^cap
          v = av + bv
          mod(av - ^floor, 4_294_967_296, _)
          anx = nx + ^period
        end

        vest(h, v, nx, av, anx, bv) do
          h >= nx
          mod(^(cap + floor - 1) - v, 4_294_967_296, _)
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
  I am the escrow rule: three keys a box's registers name, and two places its money goes.

  The whole value is paid to the seller's key or back to the buyer's, and to nobody
  else. The buyer or the arbiter releases it to the seller. The seller or the arbiter
  refunds it to the buyer. And from the height the box names, the buyer takes it back
  alone, so a seller who never answers cannot hold it for ever.

  Nobody's signature moves it anywhere else: a key says which of the two happens, and
  the rule says where the money is. So the arbiter is trusted to choose between the
  parties and with nothing more, and a buyer who releases has paid the seller and no
  one beside.

  Whether a key signed is a fact the node writes, 1 or 0, so either of two is their sum
  being past zero. The payment carries the id of the box it answers to, as a vesting
  payment does, so two escrows cannot be settled by one payment.
  """
  @spec escrow() :: Rel.t()
  def escrow do
    scalars =
      rel do
        escrow(sb, ss, sa, h, tm, v, av) do
          av = v
          sb + sa > 0
        end

        escrow(sb, ss, sa, h, tm, v, av) do
          av = v
          ss + sa > 0
        end

        escrow(sb, ss, sa, h, tm, v, av) do
          av = v
          sb = 1
          h >= tm
        end
      end

    [{_scalars, released}, {_same, refunded}, {_again, reclaimed}] = scalars.clauses
    head = for {name, _fact} <- escrow_bindings(), do: {:var, name}
    to_buyer = same(:a, :b) ++ same(:t, :i)

    %{
      scalars
      | arity: length(head),
        clauses: [
          {head, released ++ same(:a, :s) ++ same(:t, :i)},
          {head, refunded ++ to_buyer},
          {head, reclaimed ++ to_buyer}
        ]
    }
  end

  @doc """
  I am what the node fills each parameter of `escrow/0` with, in the head's order.

  The box's registers are its terms: the buyer's key in R4, the seller's in R5, the
  arbiter's in R6, each as the 32 bytes a key is known by, and the timeout in R7. `sb`,
  `ss` and `sa` are whether each of those keys signed. `b` and `s` are the same two
  registers read as words, to hold output 0's script `a` to. The arbiter is never paid,
  so its key is read for its signature alone. `h` is the height output 0 says it was
  made at, which a block before that height does not accept.
  """
  @spec escrow_bindings() :: [Contract.binding()]
  def escrow_bindings do
    [
      sb: {:signed_by, :self, 4},
      ss: {:signed_by, :self, 5},
      sa: {:signed_by, :self, 6},
      h: {:creation, {:output, 0}},
      tm: {:reg_long, :self, 7, 0},
      v: {:value, :self},
      av: {:value, {:output, 0}}
    ] ++
      digest(:b, &{:reg_word, :self, 4, &1}) ++
      digest(:s, &{:reg_word, :self, 5, &1}) ++
      digest(:i, &{:box_id, :self, &1}) ++
      digest(:a, &{:script, {:output, 0}, &1}) ++
      digest(:t, &{:reg_word, {:output, 0}, 4, &1})
  end

  @doc """
  I am a transaction settling the escrow a node's tests build: the facts a node would
  derive from one that `signers` signed, whose output 0 is under the script `paid`
  names and is dated at height `h`. The box's register holds `timeout`.
  """
  @spec settling(
          [:buyer | :seller | :arbiter],
          [non_neg_integer()],
          pos_integer(),
          pos_integer()
        ) :: [non_neg_integer()]
  def settling(signers, paid, h, timeout \\ @timeout) do
    signed = for party <- [:buyer, :seller, :arbiter], do: if(party in signers, do: 1, else: 0)
    box = split(@escrowed)

    signed ++
      [h, timeout, @held, @held] ++ split(@signer) ++ split(@seller) ++ box ++ paid ++ box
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
      rel do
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
      rel do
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
      rel do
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
  I am the five settlements of one escrow, each with its proof, for a node to spend.

  The buyer releases, the arbiter releases, the seller refunds, the arbiter refunds,
  and at the timeout the buyer takes the money back. One commitment opens for all
  five. The registers say who the three are, so it is the commitment of every escrow
  anybody makes under this rule, and one address is all of them.

  These are the facts of transactions a node's tests build, the key ids and the box id
  as the node computes them, so the same five are spent there through its validation.
  """
  @spec an_escrow_settles_five_ways() :: [Contract.t()]
  example an_escrow_settles_five_ways do
    {buyer, seller, before} = {split(@signer), split(@seller), @timeout - 10}

    spends =
      for context <- [
            settling([:buyer], seller, before),
            settling([:arbiter], seller, before),
            settling([:seller], buyer, before),
            settling([:arbiter], buyer, before),
            settling([:buyer], buyer, @timeout)
          ] do
        {:ok, contract} = Contract.build(solved(escrow(), context), escrow_bindings())
        assert Keyword.values(contract.facts) == [1 | context]
        contract
      end

    assert [_one] = Enum.uniq_by(spends, &{&1.commitment, &1.rule, &1.descriptor})
    assert length(Enum.uniq_by(spends, & &1.statement)) == 5
    assert byte_size(hd(spends).descriptor) == 265
    spends
  end

  @doc """
  I am the whole of who may send an escrow where: every set of signers, each place the
  money could go, the block before the timeout and the block of it.

  Forty-eight transactions, and the twenty-five that settle are exactly these: to the
  seller when the buyer or the arbiter signed; to the buyer when the seller or the
  arbiter signed, and from the timeout when the buyer did. Nothing settles to a third
  key whoever signs, all three together included, and nothing settles unsigned.
  """
  @spec an_escrow_pays_only_as_its_signers_may() :: [{[atom()], atom(), pos_integer()}]
  example an_escrow_pays_only_as_its_signers_may do
    payees = [seller: split(@seller), buyer: split(@signer), stranger: @payee]

    asked =
      for b <- [[], [:buyer]],
          s <- [[], [:seller]],
          a <- [[], [:arbiter]],
          {payee, paid} <- payees,
          h <- [@timeout - 1, @timeout],
          do: {{b ++ s ++ a, payee, h}, solve(escrow(), settling(b ++ s ++ a, paid, h))}

    may? = fn
      signers, :seller, _h ->
        :buyer in signers or :arbiter in signers

      signers, :buyer, h ->
        :seller in signers or :arbiter in signers or (:buyer in signers and h >= @timeout)

      _signers, :stranger, _h ->
        false
    end

    settled = for {settlement, {:ok, _statement, _trace}} <- asked, do: settlement
    refused = for {_settlement, {:error, Zkfol.Witness, refusal, _trace}} <- asked, do: refusal

    assert settled ==
             for(
               {{signers, payee, h}, _answer} <- asked,
               may?.(signers, payee, h),
               do: {signers, payee, h}
             )

    assert {length(asked), length(settled), length(refused)} == {48, 25, 23}
    assert [{:no_answer, %{relation: :escrow}}] = Enum.uniq(refused)
    settled
  end

  @doc """
  I am every settlement of the escrow, under the one commitment.

  A box is created before anyone knows who will sign for it or where its money will go.
  The twenty-five settlements `an_escrow_pays_only_as_its_signers_may/0` finds, signed by
  one party or several, to the seller or the buyer, before the timeout and at it, are
  each built here. The rule and the descriptor come out the same bytes every time, so
  one address is all of them, and only the facts and the proof move.
  """
  @spec every_settlement_opens_the_one_box() :: Contract.t()
  example every_settlement_opens_the_one_box do
    paid = %{seller: split(@seller), buyer: split(@signer)}

    spends =
      for {signers, payee, h} <- an_escrow_pays_only_as_its_signers_may() do
        context = settling(signers, paid[payee], h)
        {:ok, contract} = Contract.build(solved(escrow(), context), escrow_bindings())
        contract
      end

    assert length(Enum.uniq_by(spends, & &1.statement)) == 25
    assert [box] = Enum.uniq_by(spends, &{&1.commitment, &1.rule, &1.descriptor})
    assert box.commitment == hd(an_escrow_settles_five_ways()).commitment
    box
  end

  @doc """
  I am what a settlement leaves to whoever sends it: every fact moved up by one, on its
  own, and the moves the oracle still believes.

  A signature more never stops one. The height and the timeout are read only where the
  buyer takes the money back, and there the height may be later and the timeout may
  not. A release does not read who the buyer is, nor a refund who the seller is. That
  is all that moves. The amount in and the amount out, the box's id, the key output 0
  pays and the id it carries are held in every settlement, whoever signed it.
  """
  @spec a_settlement_leaves_the_money_to_nobody() :: %{atom() => [atom()]}
  example a_settlement_leaves_the_money_to_nobody do
    {buyer, seller} = {split(@signer), split(@seller)}

    free =
      Map.new(
        [
          released: settling([:buyer], seller, @timeout - 10),
          refunded: settling([:arbiter], buyer, @timeout - 10),
          reclaimed: settling([:buyer], buyer, @timeout)
        ],
        fn {name, context} -> {name, freed(solved(escrow(), context), escrow_bindings())} end
      )

    assert free.released == [:sb, :ss, :sa, :h, :tm | words(:b)]
    assert free.refunded == [:sb, :ss, :sa, :h, :tm | words(:s)]
    assert free.reclaimed == [:ss, :sa, :h | words(:s)]
    free
  end

  @doc """
  I am the widest number a box can hand its rule: `2^62 - 1`.

  A fact is a cell of the statement, and a statement is written only where the prover
  takes every cell at i64. A release does not read the timeout, and the timeout's column
  is in its statement all the same. So an escrow whose register holds `2^62 - 1` settles
  all five ways under the one commitment, and one whose register holds `2^62` settles
  none: each spend is refused by that value before anything is proved.

  The refusal is the spender's news, and it comes too late for the box. Whoever creates
  an escrow writes the register, and nothing here is asked when they do.
  """
  @spec a_register_past_the_width_settles_for_nobody() :: Refusal.t()
  example a_register_past_the_width_settles_for_nobody do
    {buyer, seller, edge} = {split(@signer), split(@seller), Integer.pow(2, 62)}

    settled = fn timeout ->
      for {signers, paid, h} <- [
            {[:buyer], seller, @timeout},
            {[:arbiter], seller, @timeout},
            {[:seller], buyer, @timeout},
            {[:arbiter], buyer, @timeout},
            {[:buyer], buyer, timeout}
          ] do
        context = settling(signers, paid, h, timeout)
        Contract.build(solved(escrow(), context), escrow_bindings())
      end
    end

    spends = for {:ok, contract} <- settled.(edge - 1), do: contract
    assert length(spends) == 5
    assert [Zkfol.ZincPlus.pcs_params().backend] == Enum.uniq(for(s <- spends, do: s.backend))

    assert [hd(an_escrow_settles_five_ways()).commitment] ==
             Enum.uniq(for(s <- spends, do: s.commitment))

    assert [{:error, refusal}] = Enum.uniq(settled.(edge))
    assert refusal == {:value_exceeds_statement, %{value: edge}}
    refusal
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

    <<"ZKFS", 2, num_vars::32, _num_cols::32, num_public::32, _spec::binary>> = contract.rule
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
      continuing: freed(solved(continuing(900, 5 * @cap, 900)), bindings()),
      closing: freed(solved(closing(2340, 600_000_000_000, 2340)), bindings())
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
          rel do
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
      rel do
        sum(0, 0)

        sum(n, s) do
          n > 0
          n1 = n - 1
          sum(n1, t)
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
  # still holds for: the ones the clause this spend goes down does not read.
  @spec freed(Statement.t(), [Contract.binding()]) :: [atom()]
  defp freed(statement, bindings) do
    pred = Statement.pred(statement)
    witness = Statement.witness(statement)
    {:ok, opened} = Statement.opened(statement, Keyword.keys(bindings))

    for {label, row, 1} <- Statement.claims(opened),
        [_relation, name] <- [String.split(label, ".")],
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

  # A digest as the eight words a node reads it as, most significant first.
  @spec split(<<_::256>>) :: [non_neg_integer()]
  defp split(digest), do: for(<<word::32 <- digest>>, do: word)

  # Two digests agreeing, word for word; one of them may be the words themselves.
  @spec same(atom(), atom() | [non_neg_integer()]) :: [Zkfol.Lang.Term.goal()]
  defp same(name, held) when is_atom(held),
    do: same(name, for(word <- words(held), do: {:var, word}))

  defp same(name, held),
    do: for({word, value} <- Enum.zip(words(name), held), do: {:eq, {:var, word}, value})
end
