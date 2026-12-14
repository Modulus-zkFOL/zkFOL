defmodule Examples.EContext do
  @moduledoc """
  I am the descriptor's evidence: the bytes are the node's, and what the node refuses
  is not written.
  """

  use ExExample

  import ExUnit.Assertions

  alias Zkfol.Context
  alias Zkfol.Refusal

  @doc """
  I am the descriptor as the node's own tests pin it: one fact of every kind, then the
  widest value each field takes, entry for entry what `ContextDescriptorSpec` holds the
  node to.

  Two languages write this format and one of them is consensus. A descriptor the node
  reads otherwise than I wrote it is a box locked to a rule nobody meant.
  """
  @spec a_descriptor_is_the_nodes_bytes() :: binary()
  example a_descriptor_is_the_nodes_bytes do
    counting = :binary.list_to_bin(Enum.to_list(0..31))

    kinds = [
      {:one, "00"},
      {{:const, 1_000_000_000_000}, "01000000e8d4a51000"},
      {{:count, :outputs}, "0201"},
      {:self_index, "03"},
      {{:value, :self}, "10000000"},
      {{:creation, {:output, 0}}, "11020000"},
      {{:script, {:output, 1}, 7}, "1202000107"},
      {{:box_id, :self, 0}, "1300000000"},
      {{:reg_len, {:input, 2}, 4}, "1401000204"},
      {{:reg_long, :self, 4, 0}, "15000000040000"},
      {{:reg_word, {:output, 1}, 5, 3}, "160200010503"},
      {{:tokens, {:data_input, 0}}, "17030000"},
      {{:token_id, :self, 0, 0}, "180000000000"},
      {{:token_amount, {:output, 300}, 254}, "1902012cfe"},
      {{:signed, counting}, "20" <> Base.encode16(counting, case: :lower)},
      {{:signed_by, :self, 5}, "2100000005"}
    ]

    widest = [
      {{:const, 0x7FFF_FFFF_FFFF_FFFF}, "017fffffffffffffff"},
      {{:const, 0}, "010000000000000000"},
      {{:count, :inputs}, "0200"},
      {{:count, :data_inputs}, "0202"},
      {{:value, {:input, 0xFFFF}}, "1001ffff"},
      {{:value, {:output, 0x0100}}, "10020100"},
      {{:value, {:data_input, 0x00FF}}, "100300ff"},
      {{:reg_long, {:output, 0xFFFF}, 9, 0xFFFF}, "1502ffff09ffff"},
      {{:reg_long, :self, 4, 0x0102}, "15000000040102"},
      {{:token_id, {:input, 1}, 0xFF, 7}, "18010001ff07"}
    ]

    for {fact, entry} <- kinds ++ widest do
      assert Context.descriptor([fact]) ==
               {:ok, Base.decode16!("5a4b46430101" <> entry, case: :lower)}
    end

    {:ok, descriptor} = Context.descriptor(Enum.map(kinds, &elem(&1, 0)))

    assert Base.encode16(descriptor, case: :lower) ==
             "5a4b46430110" <> Enum.map_join(kinds, &elem(&1, 1))

    descriptor
  end

  @doc """
  I am the facts the node has no entry for, none of them written.

  The node refuses each of these as it parses, so a descriptor holding one would lock
  a box nothing opens: a ninth word, a register a box's creator does not choose, the id
  of an output that has none until its transaction is made, a field past its width, a
  signature by a key of any length but 32 bytes. Past 255 facts there is no count to
  write.
  """
  @spec what_the_node_refuses_is_not_written() :: [Refusal.t()]
  example what_the_node_refuses_is_not_written do
    refused =
      for fact <- [
            {:script, :self, 8},
            {:reg_long, :self, 3, 0},
            {:reg_len, :self, 10},
            {:box_id, {:output, 0}, 0},
            {:value, {:input, 0x1_0000}},
            {:token_amount, :self, 0x100},
            {:const, -1},
            {:count, :boxes},
            {:value, :other},
            :signed,
            {:signed, <<0::248>>},
            {:signed, <<0::264>>},
            {:signed_by, :self, 3}
          ] do
        assert {:error, refusal = {:not_a_fact, %{fact: ^fact}}} =
                 Context.descriptor([:one, fact])

        refusal
      end

    assert {:ok, _fits} = Context.descriptor(List.duplicate(:one, 255))

    assert {:error, count = {:fact_count_outside_descriptor, %{facts: 256, most: 255}}} =
             Context.descriptor(List.duplicate(:one, 256))

    assert {:error, {:fact_count_outside_descriptor, %{facts: 0}}} = Context.descriptor([])
    [count | refused]
  end
end
