# I write statement vectors for the node to check: a real UAIR as `Zkfol.Uair.Wire`
# writes it, and the commitment it earns, so both languages can be shown to agree on
# what a box is locked to.
#
#   MIX_ENV=test VECTORS=<path> mix run analysis/statement_vectors.exs
#
# One record per line, space separated: name, statement bytes in lowercase hex, and
# the SHA-256 of those bytes. The node's ModulusStatementVectorsSpec reads it.
alias Zkfol.{Pipeline, Statement, Uair}
alias Zkfol.Uair.Wire

hopped = fn n ->
  {:ok, statement, _trace} =
    Pipeline.run(Pipeline.default(), %Statement{rels: [Examples.EAl.hop_rel()], args: [n]})

  {Statement.pred(statement), Statement.witness(statement)}
end

{pred, five} = hopped.(5)
{_again, sixteen} = hopped.(16)

written = fn witness, claims ->
  {:ok, uair} = Uair.emit(pred, witness, claims, 2)
  {:ok, bytes} = Wire.encode(uair)
  bytes
end

vectors = [
  {"hop-5-bare", written.(five, [])},
  {"hop-5-claimed", written.(five, [{"n", 1, 2}])},
  {"hop-16-claimed", written.(sixteen, [{"n", 1, 2}])}
]

path = System.get_env("VECTORS") || "/tmp/statement-vectors.txt"

File.write!(
  path,
  Enum.map_join(vectors, "\n", fn {name, bytes} ->
    "#{name} #{Base.encode16(bytes, case: :lower)} " <>
      Base.encode16(Wire.digest(bytes), case: :lower)
  end) <> "\n"
)

IO.puts("#{length(vectors)} vectors -> #{path} (#{File.stat!(path).size} bytes)")
