# Patches for upstream

Changes that belong in someone else's repository, kept here so the work is not
lost and the measurement behind it stays attached to the code.

## `zinc-plus-batched-merkle.patch`

Against `NethermindEth/zinc-plus` at `5c7694fe3f4ac79c658f8787fafbcb9cd2b88ee4`.
Adds `MerkleMultiProof`, `MerkleTree::prove_many` and `MerkleMultiProof::verify`
to `zip-plus/src/merkle.rs`. Purely additive: `MerkleProof` and every existing
call site are untouched, so applying it changes no behaviour until something
calls the new path.

Checked on 2026-12-13 against `mariari/zinc-plus` at `55bf115`, the pin of zkFOL
0.7.0: the patch applies cleanly there, its eight tests pass, and the byte table
below comes out the same.

zkFOL Plus now pins `Modulus-zkFOL/zinc-plus` at `ad21f9e`, which adds a test at
the end of the same file. `git apply` refuses the patch there, because the lines
just before it have changed, and `patch -p1` places it correctly at the end of
the file. Its tests have not been run at that pin.

Apply and test from the root of a zinc-plus checkout, with the path to this
folder in place of `<patches>`:

```
patch -p1 -i <patches>/zinc-plus-batched-merkle.patch
cargo test -p zip-plus --release multi_proof_tests -- --nocapture
```

### Why

A `MerkleProof` per opened leaf re-sends every node on its path, and paths into
one tree share their upper reaches. At the shapes Modulus runs, that redundancy
is most of the proof: see the Merkle share table in `../PROOF_SIZE.md`, where a
256-row trace spends 37600 of its 63168 bytes on authentication paths.

Measured by the patch's own test, at 100 opened leaves:

| leaves | tree height | separate paths | batched | saved |
|-------:|------------:|---------------:|--------:|------:|
|   2048 |          11 |          37600 |   10984 | **71%** |
|   8192 |          13 |          44000 |   17576 |   60% |
|  32768 |          15 |          50400 |   23752 |   53% |

On a 63168 byte proof at the first row that is about 42% off the whole proof.

### What it does

Nothing positional travels with the nodes. Which siblings are needed, and in
what order, is a function of the opened index set alone, and in this protocol
those indices are squeezed from the Fiat-Shamir transcript, so the verifier
already holds them. `multi_proof_plan` is that function and both sides run it.
The order is levels bottom-up, ascending node index within a level. A sibling
that is itself opened is not sent, which is where the saving comes from.

Two details the implementation has to respect and a naive version would not:
blake3 finalises the root merge differently from the merges below it, so the
top level is not the same operation; and a leaf opened twice must be opened to
the same values, or a prover is claiming two different columns at one position.

### What it does not do

It does not wire the new path into the PCS. `open_merkle_trees_for_column_inner`
writes a path inline per column and `phase_verify` reads one inline per column,
so switching them over changes the PCS transcript format and both sides have to
move together. That is a protocol change and it is the authors' call, not a
patch anyone should carry in a dependency pin. This patch is the part that can
be reviewed on its own merits: the data structure, its correctness, and the size
it saves.

### Tests included

Eight, all passing: authentication across tree heights 2 to 4096 leaves and one
to a hundred opened; agreement with opening each leaf separately; rejection of a
bent node at **every** position in turn; rejection of a bent leaf, a wrong root,
and one leaf opened to two different columns; and the byte table above.
