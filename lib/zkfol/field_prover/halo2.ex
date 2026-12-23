defmodule Zkfol.FieldProver.Halo2 do
  @moduledoc "I am the NIF of `native/zkfol_halo2`, which builds where the host asks for it."

  use Zkfol.FieldProver.Native, prover: :halo2, built: false
end
