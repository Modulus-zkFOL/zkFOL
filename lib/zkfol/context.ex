defmodule Zkfol.Context do
  @moduledoc """
  I am the spending transaction as a rule sees it: the facts a node derives from it, and
  the descriptor that says which fact each public column of a rule holds.

  A fact is one number. The node computes it from the transaction it is validating and
  writes it into the statement itself, so a spender never supplies one. A 32 byte value
  is eight facts, one per big-endian 32 bit word, most significant first, because a
  comparison's slack is one 32 bit word and a cell is narrower than 64 bits.

  ### Public API

  - `descriptor/1` writes facts as the bytes a spend carries beside its rule.

  ### The format

  Integers are big-endian, as in `Zkfol.Uair.Wire`.

      magic     4   "ZKFC"
      version   1   0x01
      count     1   1 to 255
      entries       count x (u8 kind, then the fields that kind takes)

      box           u8 ref (0 self, 1 input, 2 output, 3 data input), u16 index

      0x00  :one                                  the constant 1
      0x01  {:const, value}                       i64, not negative
      0x02  {:count, of}                          u8: 0 inputs, 1 outputs, 2 data inputs
      0x03  :self_index
      0x10  {:value, box}
      0x11  {:creation, box}
      0x12  {:script, box, word}                  word u8, 0 to 7
      0x13  {:box_id, box, word}                  no output has one yet
      0x14  {:reg_len, box, register}             register u8, 4 to 9
      0x15  {:reg_long, box, register, index}     index u16
      0x16  {:reg_word, box, register, word}
      0x17  {:tokens, box}
      0x18  {:token_id, box, slot, word}          slot u8
      0x19  {:token_amount, box, slot}
      0x20  {:signed, key}                        key 32 bytes
      0x21  {:signed_by, box, register}

  The node's `ContextDescriptor` reads exactly these bytes and refuses every other
  spelling, and its `ContextFacts` is what each fact evaluates to. Nothing here
  evaluates one: I am the vocabulary, and the node is the meaning.

  ### Who signed

  The last two are 1 if a key signed the spending transaction and 0 if not. They are
  the only facts a transaction's boxes do not hold: the signature travels with the
  proof, in a slot per such fact, in descriptor order.

  A key is known by 32 bytes, the Blake2b256 of its pay-to-public-key script, which is
  what `:script` yields word by word for a box that key owns. So a rule that pays a key
  and a rule that wants its signature name it the same way. `:signed` carries those
  bytes; `:signed_by` reads them from a register, where `:reg_word` reads them too.
  """

  alias Zkfol.Refusal

  @magic "ZKFC"
  @version 1
  @most 255

  @typedoc "A box of the spend: the one being spent, or one of the transaction's by index."
  @type box :: :self | {:input | :output | :data_input, 0..0xFFFF}

  @typedoc "Which of a 32 byte value's eight words, most significant first."
  @type word :: 0..7

  @typedoc "A register a box's creator fills: R4 to R9."
  @type register :: 4..9

  @typedoc "What a key is known by: the Blake2b256 of its pay-to-public-key script."
  @type key :: <<_::256>>

  @typedoc "One number a node derives from the spending transaction."
  @type fact ::
          :one
          | {:const, non_neg_integer()}
          | {:count, :inputs | :outputs | :data_inputs}
          | :self_index
          | {:value, box()}
          | {:creation, box()}
          | {:script, box(), word()}
          | {:box_id, box(), word()}
          | {:reg_len, box(), register()}
          | {:reg_long, box(), register(), 0..0xFFFF}
          | {:reg_word, box(), register(), word()}
          | {:tokens, box()}
          | {:token_id, box(), 0..0xFF, word()}
          | {:token_amount, box(), 0..0xFF}
          | {:signed, key()}
          | {:signed_by, box(), register()}

  defguardp is_box(box)
            when box == :self or
                   (tuple_size(box) == 2 and elem(box, 0) in [:input, :output, :data_input] and
                      elem(box, 1) in 0..0xFFFF)

  @doc "I am `facts` as the descriptor a spend carries: entry `j` fills public column `j`."
  @spec descriptor([fact()]) :: {:ok, binary()} | {:error, Refusal.t()}
  def descriptor(facts) when length(facts) in 1..@most do
    with :ok <- Refusal.refute(facts, &(entry(&1) == nil), &{:not_a_fact, %{fact: &1}}) do
      {:ok, IO.iodata_to_binary([@magic, @version, length(facts) | Enum.map(facts, &entry/1)])}
    end
  end

  def descriptor(facts),
    do: {:error, {:fact_count_outside_descriptor, %{facts: length(facts), most: @most}}}

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  # One clause per kind the node reads, guarded by what the node holds it to; nil is a
  # fact the format has no entry for.
  @spec entry(term()) :: binary() | nil
  defp entry(:one), do: <<0x00>>
  defp entry({:const, value}) when value in 0..0x7FFF_FFFF_FFFF_FFFF, do: <<0x01, value::64>>
  defp entry({:count, :inputs}), do: <<0x02, 0>>
  defp entry({:count, :outputs}), do: <<0x02, 1>>
  defp entry({:count, :data_inputs}), do: <<0x02, 2>>
  defp entry(:self_index), do: <<0x03>>
  defp entry({:value, box}) when is_box(box), do: <<0x10>> <> box(box)
  defp entry({:creation, box}) when is_box(box), do: <<0x11>> <> box(box)

  defp entry({:script, box, word}) when is_box(box) and word in 0..7,
    do: <<0x12>> <> box(box) <> <<word>>

  defp entry({:box_id, {:output, _index}, _word}), do: nil

  defp entry({:box_id, box, word}) when is_box(box) and word in 0..7,
    do: <<0x13>> <> box(box) <> <<word>>

  defp entry({:reg_len, box, register}) when is_box(box) and register in 4..9,
    do: <<0x14>> <> box(box) <> <<register>>

  defp entry({:reg_long, box, register, index})
       when is_box(box) and register in 4..9 and index in 0..0xFFFF,
       do: <<0x15>> <> box(box) <> <<register, index::16>>

  defp entry({:reg_word, box, register, word})
       when is_box(box) and register in 4..9 and word in 0..7,
       do: <<0x16>> <> box(box) <> <<register, word>>

  defp entry({:tokens, box}) when is_box(box), do: <<0x17>> <> box(box)

  defp entry({:token_id, box, slot, word}) when is_box(box) and slot in 0..0xFF and word in 0..7,
    do: <<0x18>> <> box(box) <> <<slot, word>>

  defp entry({:token_amount, box, slot}) when is_box(box) and slot in 0..0xFF,
    do: <<0x19>> <> box(box) <> <<slot>>

  defp entry({:signed, key = <<_::256>>}), do: <<0x20>> <> key

  defp entry({:signed_by, box, register}) when is_box(box) and register in 4..9,
    do: <<0x21>> <> box(box) <> <<register>>

  defp entry(_other), do: nil

  @spec box(box()) :: binary()
  defp box(:self), do: <<0, 0::16>>
  defp box({:input, index}), do: <<1, index::16>>
  defp box({:output, index}), do: <<2, index::16>>
  defp box({:data_input, index}), do: <<3, index::16>>
end
