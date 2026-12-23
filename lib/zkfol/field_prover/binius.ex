defmodule Zkfol.FieldProver.Binius do
  @moduledoc "I am the NIF of `native/zkfol_binius`, which builds where the host asks for it."

  use Zkfol.FieldProver.Native, prover: :binius, built: false
end
