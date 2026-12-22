defmodule Zkfol.Uair.Wire do
  @moduledoc """
  I am the statement on the wire: the spec a verifier is handed, and the public columns
  it reads, as one canonical byte string, and the digest a box commits to.

  A Modulus box is locked by 32 bytes. Those bytes have to pin the whole statement,
  because the spender supplies everything else. `Zkfol.Uair` holds the emission to a
  declared trace length, so the spec no longer moves under the witness; this writes that
  spec down in one form, so two nodes reading the same spend agree on what was claimed.

  What is in it is what crosses to the prover, and nothing else. The witness columns are
  absent: they are the prover's. The public columns are present in full, because the
  verifier holds them in the clear and absorbs each cell into its own transcript.

  ### Public API

  - `encode/1` writes a UAIR as the statement bytes.
  - `digest/1` is the commitment those bytes earn.
  - `commitment/1` is `digest/1` of `encode/1`, which is what a box carries.
  - `payload/1` is what a prover over a field is handed: those bytes and the witness columns.

  ### The format

  Integers are big-endian; `arg` and cells are two's complement. Every sequence is a
  32-bit count and then that many elements, so a reader never needs a length it was not
  given.

      magic     4   "ZKFS"
      version   1   0x02
      num_vars  4
      num_cols  4
      num_public 4
      width     1   0 = i64, the only width this version writes
      shifts        n x (u32 column, u32 amount)
      program       n x (u8 op, i64 arg); op 0 up, 1 down, 2 const, 3 add, 4 mul
      lookups       n x (u32 column, u32 width)
      selected      n x group; group = cols, values (u64), selections
                    selection = n x (u32 slot, u32 row)
      permuted      n x group; group = cols, pairs; pair = selection, selection
      ties          n x (u32 column, u32 row, u8 kind, u32 target); kind 0 broadcast
      reads         n x (u32 value_row, bit_rows, u32 result_row)
      public        num_public x 2^num_vars cells, column major, i64 each, uncounted
                    because num_public and num_vars already say how many there are

  The program is postfix, and every value it leaves on its stack is a constraint: the one of a
  summed UAIR, which is the kind a box commits to, or the several of a split one.

  Version 1 was this format on zkFOL 0.5.0: a lookup carried a chunk width after its
  table width, and there were no permuted groups. The first eighteen bytes, which are
  all a node reads of a contract's rule, are laid out as they were.

  The width covers every column of the trace, the witness's as well as the public ones.
  The prover takes a trace at the narrowest cells that hold every value of it, and a
  proof made at wider cells cannot be opened by a reader of these bytes. So a statement
  is written only for a trace the prover takes at i64, every cell under `2^62`, and any
  other is refused.

  The digest is SHA-256. Ergo hashes with Blake2b256, and this does not, because
  Blake2b256 is a distinct parameterisation rather than a truncation of the Blake2b-512
  that OTP's crypto offers, and a commitment neither side can compute is worth less than
  a consistent one. Nothing of Ergo's own structure is hashed here: the commitment is
  opaque to the node, which only compares it.
  """

  import Bitwise

  alias Zkfol.Refusal
  alias Zkfol.Uair
  alias Zkfol.Uair.Composed
  alias Zkfol.Uair.Plain
  alias Zkfol.ZincPlus

  @magic "ZKFS"
  @version 2
  @width_i64 0
  @broadcast 0

  @doc "I am `uair` as the statement bytes a spend carries."
  @spec encode(Uair.t()) :: {:ok, binary()} | {:error, Refusal.t()}
  def encode(uair = %Uair{}) do
    with :ok <- ZincPlus.narrow(uair.columns),
         {:ok, public} <- public_cells(uair) do
      {:ok,
       <<@magic, @version, Uair.num_vars(uair)::32, Uair.num_cols(uair)::32, uair.num_public::32,
         @width_i64>> <>
         counted(uair.shifts, fn {column, amount} -> <<column::32, amount::32>> end) <>
         counted(uair.program, &op/1) <>
         counted(Uair.word_lookups(uair), fn {column, width} -> <<column::32, width::32>> end) <>
         counted(uair.selected_lookups, &group/1) <>
         counted(uair.permuted_lookups, &pairs/1) <>
         counted(uair.point_ties, &tie/1) <>
         counted(reads(uair.mode), &read/1) <>
         public}
    end
  end

  @doc "I am the commitment `bytes` earn: the 32 bytes a box is locked by."
  @spec digest(binary()) :: binary()
  def digest(bytes), do: :crypto.hash(:sha256, bytes)

  @doc "I am the commitment `uair`'s statement earns; only a summed one has a proof to open it."
  @spec commitment(Uair.t()) :: {:ok, binary()} | {:error, Refusal.t()}
  def commitment(uair = %Uair{}) do
    with :ok <- Uair.shaped(uair, :summed),
         {:ok, bytes} <- encode(uair),
         do: {:ok, digest(bytes)}
  end

  @doc """
  I am what a prover over a field is handed of a split `uair`: the statement bytes, and the
  witness columns they leave out, each `2^num_vars` cells that fit an i64.
  """
  @spec payload(Uair.t()) :: {:ok, {binary(), [[integer()]]}} | {:error, Refusal.t()}
  def payload(uair = %Uair{}) do
    with :ok <- Uair.shaped(uair, :split),
         {:ok, bytes} <- encode(uair),
         do: {:ok, {bytes, Enum.drop(uair.columns, uair.num_public)}}
  end

  ############################################################
  #                   Private Implementation                 #
  ############################################################

  @spec counted(Enumerable.t(), (term() -> binary())) :: binary()
  defp counted(items, each) do
    written = Enum.map(items, each)
    <<length(written)::32>> <> IO.iodata_to_binary(written)
  end

  # An op and its argument; the two that take none write zero.
  @spec op(Uair.op()) :: binary()
  defp op({:up, column}), do: <<0, column::signed-64>>
  defp op({:down, shift}), do: <<1, shift::signed-64>>
  defp op({:const, k}), do: <<2, k::signed-64>>
  defp op(:add), do: <<3, 0::64>>
  defp op(:mul), do: <<4, 0::64>>

  @spec group(Zkfol.ZincPlus.Selected.t()) :: binary()
  defp group(selected) do
    counted(selected.columns, &<<&1::32>>) <>
      counted(selected.values, &<<&1::64>>) <>
      counted(selected.selections, &selection/1)
  end

  @spec pairs(Zkfol.ZincPlus.Permuted.t()) :: binary()
  defp pairs(permuted) do
    counted(permuted.columns, &<<&1::32>>) <>
      counted(permuted.pairs, fn {one, other} -> selection(one) <> selection(other) end)
  end

  @spec selection([{non_neg_integer(), non_neg_integer()}]) :: binary()
  defp selection(cells), do: counted(cells, fn {slot, row} -> <<slot::32, row::32>> end)

  @spec tie(Zkfol.ZincPlus.Tie.t()) :: binary()
  defp tie(%{column: column, row: row, target: {:broadcast, target}}),
    do: <<column::32, row::32, @broadcast, target::32>>

  @spec read(Uair.read()) :: binary()
  defp read(%{value_row: value, bit_rows: bits, result_row: result}),
    do: <<value::32>> <> counted(bits, &<<&1::32>>) <> <<result::32>>

  @spec reads(Uair.mode()) :: [Uair.read()]
  defp reads(%Plain{}), do: []
  defp reads(%Composed{reads: reads}), do: reads

  # The public columns whole, at the cube's height: what the verifier reads in the clear.
  # A cell wider than i64 has no version 1 encoding, so it is refused rather than clipped.
  @spec public_cells(Uair.t()) :: {:ok, binary()} | {:error, Refusal.t()}
  defp public_cells(uair) do
    cells = uair.columns |> Enum.take(uair.num_public) |> List.flatten()

    with :ok <-
           Refusal.refute(
             cells,
             &(&1 not in -(1 <<< 63)..((1 <<< 63) - 1)),
             &{:value_exceeds_cell, %{value: &1}}
           ) do
      {:ok, IO.iodata_to_binary(for(v <- cells, do: <<v::signed-64>>))}
    end
  end
end
