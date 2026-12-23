# Analysis

The studies and measurements behind zkFOL Plus, with the scripts that feed them and the tests of the
Modulus node. Each document keeps its figures as they were measured and says when that was. For what
zkFOL Plus does today, start with the main [README](../README.org) and the
[changelog](../CHANGELOG.org).

## Documents

| Document | What it is | Does it describe zkFOL Plus today? |
|---|---|---|
| [FINITE_FIELDS.md](FINITE_FIELDS.md) | The technical paper: how the logic keeps its exact meaning over prime and binary fields. Also as a [PDF](../paper/zkfol-plus-prime-and-binary-fields.pdf) | Yes, for the theory. The provers over a field use the constraint shape it proposes |
| [BACKENDS.md](BACKENDS.md) | The backend study: nine real statements on Zinc+, Plonky3, Stwo and halo2 | It is a study of 21 December 2026, made on prototypes. The provers have since joined the repository |
| [PROOF_SIZE.md](PROOF_SIZE.md) | Where the bytes of a Zinc+ proof go, and how well they compress | The size model does. Its tables of real statements stop at zkFOL 0.7.0 |
| [patches/](patches/README.md) | A proposed change to Zinc+ that would make its proofs smaller | It is a proposal. zkFOL Plus does not use it |
| [BASELINE.md](BASELINE.md) | Timings of zkFOL's first proof of concept, in Python on Zinc, July 2026 | No, it is kept as history. `fibonacci_scaling.svg` is its chart |
| [ZINC_COST_MODEL.md](ZINC_COST_MODEL.md) | What Zinc, the predecessor of Zinc+, cost in that proof of concept | No, it is kept as history |

## Scripts

Run them from the root of the repository. Each one explains its output at the top of the file.

| Script | What it writes |
|---|---|
| `dump_uairs.exs` | Real statements for the proof size measurements in `PROOF_SIZE.md` |
| `statement_vectors.exs` | Statements and their commitments, for the Modulus node's tests |
| `contract_vectors.exs` | Contract spends with their proofs, for the Modulus node's tests |
