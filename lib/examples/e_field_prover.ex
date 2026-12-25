defmodule Examples.EFieldProver do
  @moduledoc """
  I am the field provers' evidence: statements proved through the front door and read back
  from their bytes alone, and every forgery and alteration of them refused. I run on each
  prover that stands here, which for the tests is all of them.
  """

  use ExExample
  use Zkfol

  import Bitwise
  import ExUnit.Assertions

  alias Examples.EAl
  alias Examples.EForgery
  alias Examples.ESudoku
  alias Examples.EUser
  alias Zkfol.FieldProver
  alias Zkfol.FieldProver.Proven
  alias Zkfol.Interpretation
  alias Zkfol.Lay
  alias Zkfol.Log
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
  @spec contract() :: [Prover.Report.t()]
  example contract do
    for prover <- FieldProver.built() do
      act = [args: [1_000, 1_000, 1, 99], public: [1, 2, 3, 4], prover: prover]
      report = proved(timelock(), act)
      assert %Prover.Report{security_bits: 100, private: false} = report
      assert {:ok, %Proven{} = proven} = Zkfol.verify(report.statement, report.proof)

      assert Map.take(proven, [:field, :security_bits, :private]) ==
               Map.take(report, [:field, :security_bits, :private])

      # The trace is one column, so every cell of a public column is the fact itself.
      facts = for {_name, fact} <- report.claims, do: fact
      assert Enum.map(proven.public, &hd/1) == facts
      report
    end
  end

  @doc "A recurrence proves over any field what it proves over the integers on Zinc+."
  @spec recurrence() :: [Prover.Report.t()]
  example recurrence do
    act = [args: [100, :_, :_], public: [3]]

    reports =
      for prover <- [:zinc_plus | on_each_field()],
          do: proved(EAl.regsm(), [prover: prover] ++ act)

    fields = for {_prover, [field: field]} <- on_each_field(), do: field
    assert Enum.map(reports, & &1.field) == [nil | fields]
    assert [claims] = reports |> Enum.map(& &1.claims) |> Enum.uniq()
    assert {"regsm.c", rem(EUser.fib(101), 7919)} in claims
    reports
  end

  @doc "A sudoku solved and proved: the statement opens no cell of the grid."
  @spec sudoku() :: [Prover.Report.t()]
  example sudoku do
    for prover <- FieldProver.built() do
      report = proved(ESudoku.solved(), args: ESudoku.act(), prover: prover)
      assert {:ok, %Proven{public: public}} = Zkfol.verify(report.statement, report.proof)
      assert Enum.map(public, &Enum.uniq/1) == [[1]]
      report
    end
  end

  defmodule LeftOut do
    @moduledoc "I am a prover that no host builds."
    use Zkfol.FieldProver.Native, prover: :left_out, built: false
  end

  @doc "A prover that was not built says so by name, asked to prove or to check."
  @spec a_prover_left_out() :: Refusal.t()
  example a_prover_left_out do
    refute LeftOut.built?()
    refusal = {:prover_not_built, %{prover: :left_out}}
    settings = FieldProver.settings!(:plonky3, [])
    assert LeftOut.prove(<<>>, <<>>, 1, settings) == {:error, refusal}
    assert LeftOut.verify(<<>>, <<>>) == {:error, refusal}
    refusal
  end

  @doc "Whether the owner signed or how high the chain stood, a private proof does not say."
  @spec private_spend() :: [[Prover.Report.t()]]
  example private_spend do
    for prover <- hiding() do
      spends =
        for {signed, height} <- [{1, 99}, {0, 100}, {1, 10_000_000_000}, {0, 10_000_000_000}] do
          act = [args: [1_000, 1_000, signed, height], public: [1, 2]]
          proved(timelock(), [prover: {prover, private: true}] ++ act)
        end

      assert [statement] = spends |> Enum.map(& &1.statement) |> Enum.uniq()

      for spend <- spends,
          do: assert({:ok, %Proven{private: true}} = Zkfol.verify(statement, spend.proof))

      spends
    end
  end

  @doc "The sum of a private list is public, and nothing says which numbers it adds."
  @spec private_sum() :: [[Prover.Report.t()]]
  example private_sum do
    for prover <- hiding() do
      sums =
        for list <- [[3000, 41, 577], [577, 3000, 41], [1000, 2000, 618]] do
          act = [args: [list, :_], public: [2]]
          proved(EUser.total(), [prover: {prover, private: true}] ++ act)
        end

      assert [statement] = sums |> Enum.map(& &1.statement) |> Enum.uniq()

      for sum <- sums do
        assert {:ok, %Proven{public: public}} = Zkfol.verify(statement, sum.proof)
        assert Enum.map(public, &Enum.uniq/1) == [[3618], [1]]
      end

      sums
    end
  end

  @doc """
  The corpus the oracle sweeps proves over a field as well, private and not: a sixth of it
  here, and under `ZKFOL_PROVE` all of it on each prover and each field.
  """
  @spec corpus() :: [Prover.Report.t()]
  example corpus do
    private =
      for {prover, set} <- on_each_field(),
          prover in hiding(),
          do: {prover, [private: true] ++ set}

    {stride, choices} =
      if System.get_env("ZKFOL_PROVE"),
        do: {1, on_each_field() ++ private},
        else: {6, Enum.take(on_each_field(), 1) ++ Enum.take(private, 1)}

    for {_name, statement} <- Enum.take_every(EForgery.statements(), stride), choice <- choices do
      assert {:ok, report, _id} = Prover.prove_uair(split(statement, []), prover: choice)
      report
    end
  end

  @doc "Security that a prover cannot prove is refused, not lowered, however much it is."
  @spec unreachable_security() :: [Refusal.t()]
  example unreachable_security do
    for {prover, bits} <-
          [plonky3: 99, plonky3: 200, plonky3: 356, halo2: 127, stwo: 120, binius: 120],
        prover in FieldProver.built() do
      act = [args: [1_000, 1_000, 1, 99], prover: {prover, security_bits: bits}]
      ran = Zkfol.compile(timelock(), act)

      assert {:security_out_of_reach, _said} = refusal = Log.refusal(ran)
      assert Log.report(ran) == nil
      refusal
    end
  end

  @doc """
  A setting that would not count is raised before the act begins: `private:` beside `prover:`
  and not in it, or under Zinc+ or Stwo, which hide nothing as Binius64 does not, or a field that
  the prover does not have. So is a prover that nobody has heard of, or what is no name.
  """
  @spec misplaced_settings() :: [String.t()]
  example misplaced_settings do
    for {opts, said} <- [
          {[private: true], ":private"},
          {[prover: :plonky3, private: true], ":private"},
          {[prover: {:plonky3, field: :m31, private: true}], ":m31"},
          {[prover: {:plonky3, private: :yes}], ":yes"},
          {[prover: {:halo2, field: :goldilocks}], ":pallas"},
          {[prover: {:stwo, private: true}], "one of [false]"},
          {[prover: :groth16], ":groth16"},
          {[prover: "plonky3"], "is a name"}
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
  @spec forged_witness() :: [Refusal.t()]
  example forged_witness do
    statement = EUser.fibonacci()
    {:ok, claims} = Lay.claims(Statement.lay(statement), [2])
    uair = split(statement, claims)
    [claimed | private] = uair.columns
    forged = for v <- claimed, do: if(v == 21, do: 22, else: v)

    for prover <- FieldProver.built() do
      assert {:ok, %Prover.Report{}, _id} = Prover.prove_uair(uair, prover: prover)

      assert {:error, {:witness_refused, _said} = refusal} =
               Prover.prove_uair(%{uair | columns: [forged | private]}, prover: prover)

      refusal
    end
  end

  @doc "A proof altered by one bit, wherever it is, is refused."
  @spec altered_proof() :: [Refusal.t()]
  example altered_proof do
    for %Prover.Report{statement: statement, proof: proof} <- contract(), k <- 0..15 do
      altered = flipped(proof, div(k * (byte_size(proof) - 1), 15))
      assert {:error, {:verifier_rejected, _said} = refusal} = Zkfol.verify(statement, altered)
      refusal
    end
  end

  @doc """
  A proof stands for the one statement: not for one of another security, of other privacy, or
  of another height the box is spent at. Bytes that are no statement are refused as that, and so
  are those that say a proof of Stwo's or Binius64's hides something.
  """
  @spec altered_statement() :: [Refusal.t()]
  example altered_statement do
    for %Prover.Report{statement: statement, proof: proof, field: field} <- contract(),
        {altered, reason} <- [
          {flipped(statement, 7), :verifier_rejected},
          {flipped(statement, 8),
           if(field in [:mersenne31, :binary], do: :statement_unread, else: :verifier_rejected)},
          {flipped(statement, byte_size(statement) - 1), :verifier_rejected},
          {proof, :statement_unread}
        ] do
      assert {:error, {^reason, _said} = refusal} = Zkfol.verify(altered, proof)
      refusal
    end
  end

  # Each prover that stands here, on each of its fields.
  @spec on_each_field() :: [{FieldProver.name(), [FieldProver.option()]}]
  defp on_each_field do
    fields = [
      plonky3: :goldilocks,
      plonky3: :koala_bear,
      halo2: :pallas,
      stwo: :mersenne31,
      binius: :binary
    ]

    for {prover, field} <- fields, prover in FieldProver.built(), do: {prover, field: field}
  end

  # The provers that stand here and can hide a witness.
  @spec hiding() :: [FieldProver.name()]
  defp hiding, do: for(prover <- [:plonky3, :halo2], prover in FieldProver.built(), do: prover)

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
