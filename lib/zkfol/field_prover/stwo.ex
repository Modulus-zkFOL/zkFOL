defmodule Zkfol.FieldProver.Stwo do
  @moduledoc "I am the NIF of `native/zkfol_stwo`, which builds where the host asks for it."

  use Zkfol.FieldProver.Native, prover: :stwo, built: false
end
