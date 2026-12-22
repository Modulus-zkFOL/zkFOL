defmodule Zkfol.Plonky3.Native do
  @moduledoc """
  I am the NIF and nothing else, since a NIF module cannot be reloaded on a live node.

  My crate builds with the project. A host that proves over no field can spare itself the
  build with `config :zkfol, plonky3: false`, and I then refuse by name to prove or verify.
  """

  alias Zkfol.Plonky3
  alias Zkfol.Refusal

  built = Application.compile_env(:zkfol, :plonky3, true)
  if built, do: use(Rustler, otp_app: :zkfol, crate: "zkfol_plonky3", mode: :release)

  # What a call meets where the NIF does not stand.
  absent =
    if built,
      do: quote(do: :erlang.nif_error(:nif_not_loaded)),
      else: quote(do: {:error, {:prover_not_built, %{}}})

  @doc """
  I prove `spec` on `cells`, its witness columns of `rows` big-endian i64 cells laid end to
  end, and answer with the bytes of the statement and of the proof.
  """
  @spec prove(binary(), binary(), pos_integer(), Plonky3.settings()) ::
          {:ok, {binary(), binary()}} | {:error, Refusal.t()}
  def prove(_spec, _cells, _rows, _settings), do: unquote(absent)

  @doc "I check `proof` against `statement`, and read what they establish off the bytes alone."
  @spec verify(binary(), binary()) :: {:ok, Plonky3.Proven.t()} | {:error, Refusal.t()}
  def verify(_statement, _proof), do: unquote(absent)

  @doc "I am the name of the prover and the revision it is pinned to."
  @spec backend() :: String.t()
  def backend, do: :erlang.nif_error(:nif_not_loaded)
end
