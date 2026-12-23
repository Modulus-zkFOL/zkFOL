defmodule Zkfol.FieldProver.Plonky3 do
  @moduledoc "I am the NIF of `native/zkfol_plonky3`, which builds unless the host leaves it out."

  use Zkfol.FieldProver.Native, prover: :plonky3, built: true
end
