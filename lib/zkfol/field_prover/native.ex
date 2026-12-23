defmodule Zkfol.FieldProver.Native do
  @moduledoc """
  I make a module the NIF of one field prover and nothing else, since a NIF module cannot be
  reloaded on a live node.

  `config :zkfol, <prover>: true` builds the prover's crate with the project and `false` leaves
  it out, and `built:` says which it is where the host says neither. What is left out refuses
  by name to prove or verify.
  """

  defmacro __using__(opts) do
    quote bind_quoted: [opts: opts] do
      alias Zkfol.FieldProver
      alias Zkfol.Refusal

      prover = Keyword.fetch!(opts, :prover)
      built = Application.compile_env(:zkfol, prover, Keyword.fetch!(opts, :built))
      if built, do: use(Rustler, otp_app: :zkfol, crate: "zkfol_#{prover}", mode: :release)

      # What a call meets where the NIF does not stand.
      absent =
        if built,
          do: quote(do: :erlang.nif_error(:nif_not_loaded)),
          else: quote(do: {:error, {:prover_not_built, %{prover: unquote(prover)}}})

      @doc """
      I prove `spec` on `cells`, its witness columns of `rows` big-endian i64 cells laid end to
      end, and answer with the bytes of the statement and of the proof.
      """
      @spec prove(binary(), binary(), pos_integer(), FieldProver.settings()) ::
              {:ok, {binary(), binary()}} | {:error, Refusal.t()}
      def prove(_spec, _cells, _rows, _settings), do: unquote(absent)

      @doc "I check `proof` against `statement`, and read what they establish off their bytes."
      @spec verify(binary(), binary()) :: {:ok, FieldProver.Proven.t()} | {:error, Refusal.t()}
      def verify(_statement, _proof), do: unquote(absent)

      @doc "I say whether the prover stands here."
      @spec built?() :: boolean()
      def built?, do: unquote(built)

      @doc "I am the name of the prover and the version it is pinned to."
      @spec backend() :: String.t()
      def backend, do: :erlang.nif_error(:nif_not_loaded)
    end
  end
end
