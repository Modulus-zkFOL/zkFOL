# Where a Zinc+ proof's bytes go

Measured 2026-09-13 on this checkout, against zinc-plus
`b87cbc7cdfa226821a7dfb43b0530699b803be9f` (cargo git dep, `mariari/zinc-plus`).

Host: Intel Xeon @ 2.10GHz, 4 cores, 15 GiB, Linux 6.18.44-fc-v24, rustc
1.94.1, cargo profile `release`. Timings here are not comparable with figures
taken on other hardware; sizes are deterministic and are.

Reproduce with:

```
cd native/zkfol_zinc_plus
cargo test --release -- --nocapture --test-threads=1 measure
```

## 1. The size model

A Zip+ opening writes four things, named by zinc-plus itself in
`ZipPlusProveByteBreakdown` (`zip-plus/src/pcs/phase_prove.rs`): the row
vector `b`, one `combined_row`, the opened `column_values`, and the
`merkle_proofs`. Each committed polynomial is a `num_rows x row_len`
matrix with `num_rows = poly_size / row_len`, so:

```
proof  ~  row_len * |CombR|                      the combined row
        + COLUMN_OPENINGS * num_rows * cols * |Cw|   the opened columns
        + COLUMN_OPENINGS * log2(row_len * REP) * 32  the Merkle paths
        + a fixed remainder (commitments, sumchecks, ideal check)
```

Checked against measurement at `poly_size = 4096`, 8 columns, i64 cells
(`|CombR| = 48`, `|Cw| = 16`, `COLUMN_OPENINGS = 100`, `REP_FACTOR = 8`):

| row_len | model  | measured | error |
|--------:|-------:|---------:|------:|
|    1024 | 141952 |   140880 |  0.8% |
|    2048 | 168704 |   170704 |  1.2% |
|    4096 | 257408 |   260944 |  1.4% |

The first two terms trade against each other, and their sum is least at the
geometric mean.

## 2. The commitment shape was flat, and flat is the worst end of that trade

The pinned configuration committed every polynomial as a single row
(`row_len = poly_size`, `num_rows = 1`), which puts the whole polynomial in
`combined_row`: **proof size linear in trace length**. Sweeping `row_len` at a
fixed trace, measured, 8 columns, i64 cells:

| trace rows | flat (row_len = poly_size) | best | best row_len | smaller by |
|-----------:|---------------------------:|-----:|-------------:|-----------:|
|        256 |                      63168 | 63168 |          256 |      1.00x |
|       1024 |                     106760 | 90248 |          512 |      1.18x |
|       4096 |                     260944 | 140880 |        1024 |      1.85x |
|      16384 |                     857496 | 238616 |        2048 |      3.59x |
|      65536 |                 **refused** | 430560 |        4096 |          - |

Verification time moves with it: 16384 rows verified in 40.3 ms flat and
10.1 ms at the best shape.

At the geometric mean the sum of the two terms is `O(sqrt(poly_size * cols))`,
so the fix takes proof size from linear in trace length to square root of
trace cells.

`balanced_row_len` in `config.rs` is that closed form, evaluated from the
tier's own `size_of` values. It picks the measured optimum at every point
above, and at every point of the same sweep on the two wide tiers:

| tier    | trace | flat    | chosen  | row_len |
|---------|------:|--------:|--------:|--------:|
| i64     |  1024 |  100216 |   71544 |     256 |
| int768  |  1024 |  224920 |  179256 |     512 |
| int7040 |  1024 | 1238360 | 1038776 |     512 |

8 of 8 predicted optima matched measurement.

### The refusal at 65536

At `poly_size = 65536` and `row_len` at or above 32768 on the i64 tier, the
verifier refuses with
`PcsVerification(2, InvalidPcsOpen("Proximity failure"))`. The codeword length
is still far inside the NTT modulus, so this reads as the encoding overflowing
`Cw = i128` on a long row, which is exactly the case `IprsCode`'s own TODO
flags as unchecked ("Calculate max expected `Zt::Cw::COEFF_BIT_WIDTH` to
ensure in advance that the encoding will not overflow"). Worth reporting
upstream. The balanced shape stays well clear of it, but nothing in the
pinned code stops a caller walking into it.

### What it does for the predicates we actually run

Nothing, and that is the honest headline. `balanced_row_len` picks the same
shape flat already had at today's trace lengths, so the three predicates
recorded in the Modulus node's `DIVERGENCE.md` come out byte for byte
unchanged, measured through `mix test` and `Examples.EBench`:

| predicate | program steps | proof bytes, flat | proof bytes, balanced |
|---|---:|---:|---:|
| `power(8)` | 179 | 40916 | 40916 |
| `fibonacci(8)` | 187 | 35340 | 35340 |
| `hop(16)` | 231 | 112886 | 112886 |

A trace of about 200 rows sits at the geometric mean already, so there is no
shape to choose. The change is a growth-curve fix, not a size fix: it matters
from roughly 1024 rows upward, and it is what stops the commitment refusing
outright above 16384. Identical bytes are also the evidence that it is not a
regression on the small end.

## 3. Remaining levers, largest first

1. **Merkle paths are not batched.** `open_merkle_trees_for_column_inner`
   calls `MerkleTree::prove(column_idx)` once per opening and writes each
   sibling path whole, so 100 openings pay 100 independent paths into one
   tree. Deduplicating the shared upper nodes (a standard multiproof) saves,
   by direct simulation over 400 random draws of 100 leaves, a near constant
   **~24 KB per proof** at every tree height from 2^9 to 2^17 leaves: the
   collisions are concentrated in the bottom levels. On a 63 KB proof that is
   38%. This is the largest single win left and it is an upstream change.

2. **`CombR` looks over-provisioned at the i64 tier.** `CombR = Int<6>`, 384
   bits, holds a combination of at most `num_rows` i64 cells against i128
   challenges: about 64 + 128 + log2(num_rows) + log2(cols) bits, roughly 205
   at the shapes we use. `Int<4>` would cut the `combined_row` term by a
   third. Not attempted here: "it still verified" is not an overflow
   argument, and this needs the real bound from the Zinc+ authors.

3. **`COLUMN_OPENINGS = 100` is the soundness parameter.** Both the column
   and Merkle terms are linear in it. At inverse rate 8 the per-query
   rejection probability is high, so the count needed for a given security
   level may be well under 100, but that is a question for the Zinc+
   security analysis, not something to tune by measurement.

4. **Cell width is the multiplier.** The same 1024-row statement costs 71544
   bytes at i64, 179256 at 768-bit cells and 1038776 at 7040-bit cells.
   Keeping values inside the narrow tier is worth more than any shape change.
   This is what `Zkfol.Doubling` is for.

5. **`MLE_FIRST` is not a size lever.** Proving with the const generic set
   true rather than false gave byte-for-byte identical proofs at all 21
   measured points, and no reliable prove-time difference. Tested and
   discarded.

## 4. What the arithmetisation paper offers here

Gabbay, *Arithmetisation of computation via polynomial semantics for
first-order logic* (Journal of Applied Logics 12:6), is a front end paper and
says so: Remark 5.1.3(1), "The scheme above is not succinct: the prover has to
communicate all of `s(evl)` to the verifier". It defers the cryptographic
scheme to future work and, in Remark 6.1.1(1), points at Zinc (ePrint
2025/316) as the candidate, which is what this repo already runs. So it
contains no unclaimed size win.

Its Remark 6.2.1 cost model is still worth reading against the numbers above,
because it is the same shape: rows are cheap, width costs, and width is
bounded by the count of distinct deduplicated calls. Its one genuinely
size-relevant proposal is Section 5.2, checking recognised built-ins
(bitwise expansion, range checks on pointers) natively instead of as in-circuit
validity predicates. That shrinks the trace at a stated cost in zero
knowledge, and Section 5.2 ends by calling the practice future work.
