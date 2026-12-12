# I write contract vectors for the node to check: spends `Zkfol.Contract` built, so both
# languages can be shown to agree on the commitment a box is locked by, on the statement
# a node assembles from a rule and its facts, and on the proof that opens it.
#
#   MIX_ENV=test VECTORS=<path> mix run analysis/contract_vectors.exs
#
# One record per line, space separated, bytes in lowercase hex:
#
#   name
#   rule          context extension variable 0
#   descriptor    context extension variable 1
#   commitment    SHA-256 of "ZKFC", 0x01, the rule's length as u32, the rule, the descriptor
#   facts         decimal, comma separated, one per descriptor entry
#   statement     SHA-256 of the rule followed by each fact at every cell of its column
#   proof         raw deflate, as the node's ProofCompression inflates it
#
# The first three are spends of one vesting box, two continuing and one closing, so their
# rule, descriptor and commitment are the same bytes. The fourth binds no fact at all: its
# descriptor is the presence alone. The fifth holds a box to moving whole to output 0, and
# its facts are two values and no hash, so a node's test can build the transaction they
# are true of. The next two are that rule with a signature asked for as well: of the key
# whose secret is 1, named in the descriptor, and of whichever key the box's R4 names.
# The proof is the proof alone, and the node's tests put the signature in front of it.
# The eighth asks about that key's signature and is spent without it, down the clause a
# height opens. The last five are one escrow box settled each way it can be, at the facts
# of the transactions the node's tests build, so their rule, descriptor and commitment
# are the same bytes.
alias Examples.EContract

deflated = fn proof ->
  z = :zlib.open()
  :ok = :zlib.deflateInit(z, :best_compression, :deflated, -15, 9, :default)
  bytes = IO.iodata_to_binary(:zlib.deflate(z, proof, :finish))
  :zlib.close(z)
  bytes
end

hex = &Base.encode16(&1, case: :lower)

vectors =
  Enum.zip(
    ~w(vest-continue vest-continue-later vest-close no-facts whole-value signed-whole
       signed-register signed-or-late escrow-release escrow-release-arbiter escrow-refund
       escrow-refund-arbiter escrow-reclaim),
    EContract.one_commitment_opens_every_spend() ++
      [EContract.a_rule_absent_holds_for_anything(), EContract.a_box_that_moves_whole()] ++
      EContract.a_box_only_its_key_moves() ++
      [List.last(EContract.a_signature_asked_about_is_not_always_needed())] ++
      EContract.an_escrow_settles_five_ways()
  )

path = System.get_env("VECTORS") || "/tmp/contract-vectors.txt"

File.write!(
  path,
  Enum.map_join(vectors, "\n", fn {name, contract} ->
    Enum.join(
      [
        name,
        hex.(contract.rule),
        hex.(contract.descriptor),
        hex.(contract.commitment),
        Enum.map_join(contract.facts, ",", &elem(&1, 1)),
        hex.(:crypto.hash(:sha256, contract.statement)),
        hex.(deflated.(contract.proof))
      ],
      " "
    )
  end) <> "\n"
)

IO.puts("#{length(vectors)} vectors -> #{path} (#{File.stat!(path).size} bytes)")
