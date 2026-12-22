defmodule Examples.EPlonky3 do
  @moduledoc """
  I am the field prover's evidence: statements proved through the front door and read back
  from their bytes alone, and every forgery and alteration of them refused.
  """

  use ExExample
  use Zkfol

  import Bitwise
  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EForgery
  alias Examples.ESudoku
  alias Examples.EUser
  alias Zkfol.Interpretation
  alias Zkfol.Lay
  alias Zkfol.Log
  alias Zkfol.Plonky3.Proven
  alias Zkfol.Prover
  alias Zkfol.Refusal
  alias Zkfol.Statement
  alias Zkfol.Uair

  # The owner can always spend, and from height 100 anyone can.
  defrel timelock(value, out, signed, height) do
    out = value
    signed = 1
  end

  defrel timelock(value, out, signed, height) do
    out = value
    height >= 100
  end

  @doc "A contract-sized rule: whoever holds the two byte strings reads the facts it proved."
  @spec contract() :: Prover.Report.t()
  example contract do
    report =
      proved(timelock(), args: [1_000, 1_000, 1, 99], public: [1, 2, 3, 4], prover: :plonky3)

    assert %Prover.Report{field: :goldilocks, security_bits: 100, private: false} = report
    assert {:ok, %Proven{} = proven} = Zkfol.verify(report.statement, report.proof)

    assert Map.take(proven, [:field, :security_bits, :private]) ==
             Map.take(report, [:field, :security_bits, :private])

    # The trace is one column, so every cell of a public column is the fact itself.
    assert Enum.map(proven.public, &hd/1) == for({_name, fact} <- report.claims, do: fact)
    report
  end

  @doc "A recurrence proves over either field what it proves over the integers on Zinc+."
  @spec recurrence() :: [Prover.Report.t()]
  example recurrence do
    act = [args: [100, :_, :_], public: [3]]

    reports =
      for prover <- [:zinc_plus, :plonky3, {:plonky3, field: :koala_bear}],
          do: proved(EAl.regsm(), [prover: prover] ++ act)

    assert Enum.map(reports, & &1.field) == [nil, :goldilocks, :koala_bear]
    assert [claims] = reports |> Enum.map(& &1.claims) |> Enum.uniq()
    assert {"regsm.c", rem(EUser.fib(101), 7919)} in claims
    reports
  end

  @doc "A sudoku solved and proved: the statement opens no cell of the grid."
  @spec sudoku() :: Prover.Report.t()
  example sudoku do
    report = proved(ESudoku.solved(), args: ESudoku.act(), prover: :plonky3)
    assert {:ok, %Proven{public: []}} = Zkfol.verify(report.statement, report.proof)
    report
  end

  @doc "Whether the owner signed or how high the chain stood, a private proof does not say."
  @spec private_spend() :: [Prover.Report.t()]
  example private_spend do
    spends =
      for {signed, height} <- [{1, 99}, {0, 100}, {1, 10_000_000_000}, {0, 10_000_000_000}] do
        proved(timelock(),
          args: [1_000, 1_000, signed, height],
          public: [1, 2],
          prover: {:plonky3, private: true}
        )
      end

    assert [statement] = spends |> Enum.map(& &1.statement) |> Enum.uniq()

    for spend <- spends,
        do: assert({:ok, %Proven{private: true}} = Zkfol.verify(statement, spend.proof))

    spends
  end

  @doc "The sum of a private list is public, and nothing says which numbers it adds."
  @spec private_sum() :: [Prover.Report.t()]
  example private_sum do
    sums =
      for list <- [[3000, 41, 577], [577, 3000, 41], [1000, 2000, 618]] do
        proved(EUser.total(), args: [list, :_], public: [2], prover: {:plonky3, private: true})
      end

    assert [statement] = sums |> Enum.map(& &1.statement) |> Enum.uniq()

    for sum <- sums do
      assert {:ok, %Proven{public: public}} = Zkfol.verify(statement, sum.proof)
      assert Enum.map(public, &Enum.uniq/1) == [[3618], [1]]
    end

    sums
  end

  @doc """
  The corpus the oracle sweeps proves over a field as well, private and not: a sixth of it
  here, and under `ZKFOL_PROVE` all of it over each field.
  """
  @spec corpus() :: [Prover.Report.t()]
  example corpus do
    every =
      for field <- [:goldilocks, :koala_bear],
          private <- [false, true],
          do: [field: field, private: private]

    {stride, settings} =
      if System.get_env("ZKFOL_PROVE"), do: {1, every}, else: {6, [[], [private: true]]}

    for {_name, statement} <- Enum.take_every(EForgery.statements(), stride), opts <- settings do
      assert {:ok, report, _id} =
               Prover.prove_uair(split(statement, []), prover: {:plonky3, opts})

      report
    end
  end

  @doc "Security no parameters prove for this field is refused, not lowered, however much it is."
  @spec unreachable_security() :: [Refusal.t()]
  example unreachable_security do
    for bits <- [99, 200, 356] do
      ran =
        Zkfol.compile(timelock(),
          args: [1_000, 1_000, 1, 99],
          prover: {:plonky3, security_bits: bits}
        )

      assert {:security_out_of_reach, _said} = refusal = Log.refusal(ran)
      assert Log.report(ran) == nil
      refusal
    end
  end

  @doc """
  A setting that would not count is raised before the act begins: `private:` beside `prover:`
  and not in it, or under Zinc+, which has none, or a field that is no field.
  """
  @spec misplaced_settings() :: [String.t()]
  example misplaced_settings do
    for {opts, said} <- [
          {[private: true], ":private"},
          {[prover: :plonky3, private: true], ":private"},
          {[prover: {:plonky3, field: :m31, private: true}], ":m31"},
          {[prover: {:plonky3, private: :yes}], ":yes"}
        ] do
      raised =
        assert_raise ArgumentError, fn ->
          Zkfol.compile(timelock(), [args: [1_000, 1_000, 1, 99]] ++ opts)
        end

      assert raised.message =~ said
      raised.message
    end
  end

  @doc "A witness holding fibonacci 8 to be 22 is refused."
  @spec forged_witness() :: Refusal.t()
  example forged_witness do
    statement = EUser.fibonacci()
    {:ok, claims} = Lay.claims(Statement.lay(statement), [2])
    uair = split(statement, claims)
    assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, prover: :plonky3)

    [claimed | private] = uair.columns
    forged = for v <- claimed, do: if(v == 21, do: 22, else: v)

    assert {:error, {:witness_refused, _said} = refusal} =
             Prover.prove_uair(%{uair | columns: [forged | private]}, prover: :plonky3)

    refusal
  end

  @doc "A proof altered by one bit, wherever it is, is refused."
  @spec altered_proof() :: [Refusal.t()]
  example altered_proof do
    %Prover.Report{statement: statement, proof: proof} = contract()

    for k <- 0..15 do
      altered = flipped(proof, div(k * (byte_size(proof) - 1), 15))
      assert {:error, {:verifier_rejected, _said} = refusal} = Zkfol.verify(statement, altered)
      refusal
    end
  end

  @doc """
  A proof stands for the one statement: not for one of another security, of other privacy, or
  of another height the box is spent at. Bytes that are no statement are refused as that.
  """
  @spec altered_statement() :: [Refusal.t()]
  example altered_statement do
    %Prover.Report{statement: statement, proof: proof} = contract()

    refusals =
      for at <- [7, 8, byte_size(statement) - 1] do
        assert {:error, {:verifier_rejected, _said} = refusal} =
                 Zkfol.verify(flipped(statement, at), proof)

        refusal
      end

    assert {:error, {:statement_unread, _said} = unread} = Zkfol.verify(proof, statement)
    [unread | refusals]
  end

  @spec split(Statement.t(), [Interpretation.claim()]) :: Uair.t()
  defp split(statement, claims) do
    {:ok, uair} =
      Uair.emit(Statement.pred(statement), Statement.witness(statement), claims, nil, :split)

    uair
  end

  @spec flipped(binary(), non_neg_integer()) :: binary()
  defp flipped(bytes, at) do
    <<before::binary-size(at), byte, rest::binary>> = bytes
    <<before::binary, bxor(byte, 1), rest::binary>>
  end

  @spec proved(Zkfol.Lang.Rel.t(), keyword()) :: Prover.Report.t()
  defp proved(rel, opts) do
    ran = Zkfol.compile(rel, opts)
    assert %Prover.Report{} = report = Log.report(ran)
    report
  end
end
