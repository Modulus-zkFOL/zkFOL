# I write each predicate's UAIR out exactly as the NIF receives it, so the Rust
# side can prove the real statement rather than a synthetic stand-in.
#
# The proof bytes never reach the BEAM: `Zkfol.ZincPlus` gets a byte count back,
# not the proof. So the measurement runs on the Rust side, and this is the half
# that gets it a real payload to work from.
#
#   MIX_ENV=test DUMP_DIR=/tmp/uairs mix run analysis/dump_uairs.exs
#   cd native/zkfol_zinc_plus && ZKFOL_UAIR_DIR=/tmp/uairs \
#     cargo test --release -- --nocapture --test-threads=1 how_far_a_real_proof
#
# Each emission is written twice: `<name>.uair`, the whole payload including the
# witness, which the Rust side proves, and `<name>.stmt`, the same emission as
# `Zkfol.Uair.Wire` writes it, which is the statement alone and is what a verifier
# is handed.
#
# The uair format is whitespace-separated tokens, each section a label and a count;
# `parse_dump` in native/zkfol_zinc_plus/src/measure.rs reads it back. Only i64
# cells are written, because that is the only width the Rust reader takes; a
# statement needing wider cells says so and is skipped.
alias Zkfol.{Pipeline, Statement, Uair, Interpretation}
alias Zkfol.Uair.Wire
alias Zkfol.Uair.{Plain, Composed}

defmodule Dump do
  def ints(list), do: Enum.map_join(list, " ", &to_string/1)

  def cells(selection),
    do: "#{length(selection)} " <> Enum.map_join(selection, " ", fn {s, r} -> "#{s} #{r}" end)

  def reads(%Plain{}), do: []
  def reads(%Composed{reads: rs}), do: for(r <- rs, do: {r.value_row, r.bit_rows, r.result_row})

  def render(uair) do
    rs = reads(uair.mode)
    cols = uair.columns
    rows = cols |> List.first([]) |> length()

    [
      "num_cols #{length(cols)}",
      "num_public #{uair.num_public}",
      "num_vars #{Uair.num_vars(uair)}",
      "shifts #{length(uair.shifts)} " <>
        Enum.map_join(uair.shifts, " ", fn {a, b} -> "#{a} #{b}" end),
      "program #{length(uair.program)} " <>
        Enum.map_join(uair.program, " ", fn
          {op, arg} -> "#{op} #{arg}"
          op -> "#{op} 0"
        end),
      "word_lookups #{length(Uair.word_lookups(uair))} " <>
        Enum.map_join(Uair.word_lookups(uair), " ", fn {a, b} -> "#{a} #{b}" end),
      "selected #{length(uair.selected_lookups)} " <>
        Enum.map_join(uair.selected_lookups, " ", fn g ->
          "#{length(g.columns)} #{ints(g.columns)} #{length(g.values)} #{ints(g.values)} " <>
            "#{length(g.selections)} " <>
            Enum.map_join(g.selections, " ", &cells/1)
        end),
      "permuted #{length(uair.permuted_lookups)} " <>
        Enum.map_join(uair.permuted_lookups, " ", fn g ->
          "#{length(g.columns)} #{ints(g.columns)} #{length(g.pairs)} " <>
            Enum.map_join(g.pairs, " ", fn {one, other} -> cells(one) <> " " <> cells(other) end)
        end),
      "point_ties #{length(uair.point_ties)} " <>
        Enum.map_join(uair.point_ties, " ", fn t ->
          {:broadcast, target} = t.target
          "#{t.column} #{t.row} #{target}"
        end),
      "reads #{length(rs)} " <>
        Enum.map_join(rs, " ", fn {v, bits, res} ->
          "#{v} #{length(bits)} #{ints(bits)} #{res}"
        end),
      "cells #{length(cols)} #{rows} " <> Enum.map_join(cols, " ", &ints/1)
    ]
    |> Enum.join("\n")
  end
end

out = System.get_env("DUMP_DIR") || "/tmp"

alias Examples.{EAl, EDoubling, EUser}

hop = fn n ->
  {:ok, statement, _trace} =
    Pipeline.run(Pipeline.default(), %Statement{rels: [EAl.hop_rel()], args: [n]})

  {Statement.pred(statement), Statement.witness(statement), []}
end

whole = fn statement ->
  {Statement.pred(statement), Statement.witness(statement), Statement.claims(statement)}
end

sweep =
  for n <- [32, 64, 128, 256, 512, 1000, 2000] do
    {"regmod_#{String.pad_leading(to_string(n), 4, "0")}",
     fn -> whole.(EUser.registers_mod(n)) end}
  end

statements =
  sweep ++
    [
      {"hop_5", fn -> hop.(5) end},
      {"hop_16", fn -> hop.(16) end},
      {"hop_64", fn -> hop.(64) end},
      {"power_2p32", fn -> whole.(EUser.power(32)) end},
      {"fib_32_registers", fn -> whole.(EUser.registers(32)) end},
      {"fib_10000_doubled", fn -> whole.(EDoubling.rewritten_fibonacci(10_000)) end},
      {"fib_10000_doubled_mod", fn -> whole.(EDoubling.rewritten_fibonacci_mod(10_000, 7919)) end}
    ]

for {name, build} <- statements do
  built =
    try do
      {pred, witness, claims} = build.()
      {:ok, uair} = Uair.emit(pred, witness, claims)
      {:ok, uair, witness}
    rescue
      e -> {:no, Exception.message(e) |> String.slice(0, 120)}
    end

  with {:ok, uair, witness} <- built do
    values = List.flatten(uair.columns)

    cond do
      Enum.any?(values, &(&1 < 0)) ->
        IO.puts("#{name}: negative cell, skipped")

      Enum.any?(values, &(&1 >= Integer.pow(2, 62))) ->
        IO.puts("#{name}: needs a wider cell than i64, skipped")

      true ->
        path = Path.join(out, "#{name}.uair")
        File.write!(path, Dump.render(uair))

        # The same emission as the wire carries it, so the Rust side can verify from
        # the statement alone rather than from the payload it proved.
        {:ok, statement} = Wire.encode(uair)
        File.write!(Path.join(out, "#{name}.stmt"), statement)

        IO.puts(
          "#{name}: len #{Interpretation.len(witness)}, num_vars #{Uair.num_vars(uair)}, " <>
            "#{length(uair.columns)} cols -> #{File.stat!(path).size} bytes, " <>
            "statement #{byte_size(statement)} bytes"
        )
    end
  else
    {:no, said} -> IO.puts("#{name}: not built, #{said}")
  end
end
