# Where a Zinc+ proof's bytes go

> **Note, 23 December 2026.** This is a record of Zinc+ proofs measured between September and
> December 2026, up to zkFOL 0.7.0. The Zinc+ dependency is now `Modulus-zkFOL/zinc-plus` at
> `ad21f9e`, and the commands below run against it. The comparison change in
> [CHANGELOG.org](../CHANGELOG.org) has since given new statement bytes, and so new sizes, to every
> rule with a comparison, `natural`, `mod` or `all_distinct` in it, or a read at a computed
> position. That covers most of the real statements in Sections 2c and 2d. For example, the vesting
> rule went from 10,585 to 7,117 bytes, and the escrow's proof from 59,816 to 75,605 bytes. The size
> model and the commitment shape described here are still the ones Zinc+ uses. For the proof sizes of
> all the provers today, see the tables in the main [README](../README.org).

First measured on 2026-09-13, against zinc-plus
`b87cbc7cdfa226821a7dfb43b0530699b803be9f`, which was then a cargo git dependency on
`mariari/zinc-plus`. Sections 2c and 2d name the later versions they were measured on.

Host: Intel Xeon @ 2.10GHz, 4 cores, 15 GiB, Linux 6.18.44-fc-v24, rustc 1.91.0,
cargo profile `release`. The compiler is 1.91.0 and not the 1.94.1 this host
defaults to, because `native/zkfol_zinc_plus/rust-toolchain.toml` pins it; every
figure below was taken with the pinned one, and earlier revisions of this file
said 1.94.1 because they read the default rather than the override. Timings here are not comparable with figures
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

### The refusal at 65536 is an integer overflow, not a proximity problem

Turning on the prover's own overflow checks, which the pinned config had off
because the upstream bench has them off, renames the failure:

```
panicked at zip-plus/src/code/iprs/pntt/radix8/butterfly.rs:39: Addition overflow
panicked at zip-plus/src/code/iprs.rs:101: Multiplication by twiddle should not overflow
```

So the encoder overflows its codeword type and emits something that is not an
encoding of anything, and the verifier then correctly reports that it is not
close to the code. `IprsCode`'s own TODO says the check is missing: "Calculate
max expected `Zt::Cw::COEFF_BIT_WIDTH` to ensure in advance that the encoding
will not overflow". Worth reporting upstream, because with checks off it is a
silent wrong answer rather than an error.

Every width up to 16384 encodes and verifies under checks, at all three cell
widths; 32768 is the first that panics. `MAX_SAFE_ROW_LEN` caps the commitment
shape there, and `PERFORM_CHECKS` now stays on: measured cost is within noise
to 4096 trace rows, about 7% at 16384 and 14% at 65536, which is a small price
for a loud failure over a quiet one.

### The old note on the refusal


At `poly_size = 65536` and `row_len` at or above 32768 on the i64 tier, the
verifier refuses with
`PcsVerification(2, InvalidPcsOpen("Proximity failure"))`. The codeword length
is still far inside the NTT modulus, so this reads as the encoding overflowing
`Cw = i128` on a long row, which is exactly the case `IprsCode`'s own TODO
flags as unchecked ("Calculate max expected `Zt::Cw::COEFF_BIT_WIDTH` to
ensure in advance that the encoding will not overflow"). Worth reporting
upstream. The balanced shape stays well clear of it, but nothing in the
pinned code stops a caller walking into it.

### 0.5.0 made real proofs about 40% bigger, and the synthetic ones did not move

Measured after merging zkFOL 0.5.0, which moves the zinc-plus pin from `b87cbc7`
to `66776a3` (the head of `mariari/pointer-query`).

The synthetic traces in `measure.rs` are almost unchanged: every one is exactly
five bytes larger, and the compression ratios hold to three figures. Real
predicates are a different story:

| predicate | 0.4.0 | 0.5.0 | change | program steps |
|---|---:|---:|---:|---|
| `power(8)` | 40916 | 55932 | **+37%** | 179 to 175 |
| `fibonacci(8)` | 35340 | 52452 | **+48%** | 187 to 167 |
| `hop(16)` | 112886 | 161291 | **+43%** | 231 to 251 |

Two of the three got *shorter* in program steps and still grew by nearly half,
so this is not the predicates doing more work. It is the compiler emitting a
different trace shape. 0.5.0's `Spec` drops `bin_cols` and `lookups` and gains
`word_lookups`, `selected` and `point_ties`, which is new structure the proof
has to carry. The synthetic benchmark uses none of it, which is exactly why it
did not move and why it is no longer a proxy for anything.

**The consequence for Modulus is a threshold, not a percentage.** Ergo's input
proof field holds 65535 bytes, and compression measured between 2.40x and 2.91x
depending on shape. So:

| predicate | raw | compression needed to fit |
|---|---:|---:|
| `power(8)` | 55932 | 0.85x, fits uncompressed |
| `fibonacci(8)` | 52452 | 0.80x, fits uncompressed |
| `hop(16)` | 161291 | **2.46x** |

`hop(16)` now needs 2.46x against a measured band whose bottom is 2.40x. On
0.4.0 it needed 1.72x and had room to spare. The largest predicate we can
actually run has gone from comfortably inside the field to sitting on the edge
of it, and which side it lands depends on the shape of the individual proof.

That reopened the question compression closed. Version 2, proofs carried in the
block's `BlockProofs` section, was deferred on the evidence that everything fit
inline, and for `hop` that evidence looked gone.

**Section 2c settles it, and the other way.** The 2.40x floor came off synthetic
proofs, and a real `hop` proof compresses 8.48x, to 19023 bytes. The threshold
above is real; the band it was measured against was not the right band. What
does reopen version 2 is trace depth, which 2c pins down.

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

## 2b. Proofs compress by about 2.5x

The Zinc+ paper (ePrint 2026/855, Table 4) reports every proof size compressed
and puts the ratio at roughly 2x with zstd-3. It holds here, and a little
better, because zstd is not installed on this host and both available
compressors are stronger than zstd-3:

Figures re-run on the 0.5.0 pin, so each raw size is the five bytes above what
sections 1 and 2 record; the ratios are the same to three figures either way.

| trace | cols | raw | gzip -6 | ratio | xz -6 | ratio |
|------:|-----:|----:|--------:|------:|------:|------:|
|   256 |    4 |  52149 | 20870 | 2.50x | 20260 | 2.57x |
|  1024 |    4 |  71549 | 29795 | 2.40x | 28256 | 2.53x |
|  4096 |    8 | 140885 | 51947 | 2.71x | 48460 | 2.91x |

Those are synthetic proofs: a two-column constraint over a wide, shallow trace.
Section 2c measures the same thing on proofs of predicates the pipeline
actually emits, and the ratio there runs from 1.86x to 10.8x. Read the band
above as the shape of the curve, not as a figure to size anything by.

That a Ligero-style proof compresses this well is not a surprise: most of its
bulk is the combined row and the opened columns, integers whose high limbs are
mostly zero at the widths we use.

It matters for Modulus more than for Zinc+. Ergo's input proof field tops out
at 65535 bytes, and raw, a 1024-row trace already exceeds it. Every synthetic
shape measured here fits once compressed, including the 4096-row one, which is
what put the block's proofs section down as an optimisation rather than a
necessity. Section 2c is where that conclusion stops holding.

There is a trap in taking it, and it is worth stating before anyone builds on
this. If the wire format carries compressed bytes and the node prices a spend
by the length of what it received, a highly compressible proof buys cheap
admission and expensive verification, which is a zip bomb with extra steps.
Pricing has to follow the decompressed length, under a hard cap checked during
decompression, or the format has to stay raw and compression has to live in
transport where consensus never sees it. That is a consensus format decision,
not an implementation detail. The Modulus node has since taken the first course:
it prices a spend by the inflated length of its proof, under a cap it checks while
inflating.

## 2c. On real predicates the ratio runs 1.86x to 10.8x, and it decays with depth

Everything in 2b was measured on a synthetic UAIR: `col0 + col1 = 0`, four or
eight columns, a trace hundreds or thousands of rows deep. A predicate the
pipeline emits looks nothing like that. `hop` is eight rows and twelve columns
with a pointer query and three word lookups; the doubled `fibonacci` kernel is
sixteen rows and thirty-eight columns. When the backend pin moved to 0.5.0 the
synthetic proofs did not change size and the real ones grew about 40% (section
2's last subsection), so a compression figure taken off the synthetic proof had
already stopped saying anything about a real one.

So this measures the real bytes. `analysis/dump_uairs.exs` writes each
predicate's UAIR out exactly as the NIF receives it; the Rust test
`how_far_a_real_proof_compresses` reads those dumps back, proves each one and
squeezes the proof it produced. Both halves are checked in, so the table can be
reproduced at the version it was measured on.

The proving path is the production one: the test calls the same `run/4` that
`verdict/1` calls off the prover thread, with the same `None` row length, so the
proof measured is the proof a spend would carry.

Intel Xeon @ 2.10GHz, 4 cores, 15 GiB, Linux 6.18.44-fc-v24, rustc 1.91.0,
cargo release, `zinc-plus-66776a3`, gzip 1.12 and xz 5.4.5.

| statement | vars | cols | rows | raw | gzip -9 | ratio | xz -9 | ratio | inline |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `hop(5)` | 3 | 12 | 8 | 161291 | 19265 | 8.37x | 14880 | 10.84x | fits |
| `hop(16)` | 3 | 12 | 8 | 161291 | 19023 | 8.48x | 14968 | 10.78x | fits |
| `hop(64)` | 3 | 12 | 8 | 161291 | 18929 | 8.52x | 15052 | 10.72x | fits |
| `fibonacci(10000)` doubled mod 7919 | 4 | 38 | 16 | 269790 | 54546 | 4.95x | 48160 | 5.60x | fits |
| `fibonacci(32)` registers | 6 | 6 | 64 | 65102 | 28255 | 2.30x | 27512 | 2.37x | fits |
| `power(2^32)` | 6 | 7 | 64 | 67258 | 29778 | 2.26x | 29128 | 2.31x | fits |
| `fibonacci(32)` registers mod | 6 | 8 | 64 | 96777 | 33542 | 2.89x | 32684 | 2.96x | fits |
| `fibonacci(64)` registers mod | 7 | 8 | 128 | 104830 | 39672 | 2.64x | 38876 | 2.70x | fits |
| `fibonacci(128)` registers mod | 8 | 8 | 256 | 116055 | 48617 | 2.39x | 47636 | 2.44x | fits |
| `fibonacci(256)` registers mod | 9 | 8 | 512 | 130900 | 58413 | 2.24x | 56996 | 2.30x | fits |
| `fibonacci(512)` registers mod | 10 | 8 | 1024 | 148501 | 74546 | 1.99x | 73016 | 2.03x | **over** |
| `fibonacci(1000)` registers mod | 10 | 8 | 1024 | 148501 | 79640 | 1.86x | 77688 | 1.91x | **over** |
| `fibonacci(2000)` registers mod | 11 | 8 | 2048 | 176410 | 95055 | 1.86x | 91308 | 1.93x | **over** |

One gap in the coverage: the dump writes i64 cells only, so the exact doubled
`fibonacci(10000)`, whose cells need the 7040 bit width (F(10000) has 6,942
bits), is absent. Every row above is a statement that proves at i64.

Three things fall out of it.

**`hop` was never in trouble.** The 40% growth in 0.5.0 took `hop(16)` to
161291 raw, and against the 2.40x floor of the synthetic band that needed 2.46x
to fit, which it looked unlikely to get. It gets 8.48x. A `hop` proof is
nineteen kilobytes deflated, under a third of the field. The concern was an
artefact of pricing a real proof off a synthetic ratio.

**The ratio is a function of trace depth, and it decays.** The seven rows of
the `registers mod` sweep are the same predicate at seven trace lengths, so
nothing varies but depth: 2.89x at 64 rows falling to 1.86x at 2048. A shallow
trace takes a hundred openings from a codeword only a few dozen positions long,
so positions are opened more than once and deflate eats the repeats. As the codeword grows past
the opening count the repetition stops and what is left is field elements,
which do not compress. `hop`'s 8.5x is the extreme of the same effect: eight
rows, sixty-four codeword positions, a hundred openings.

**The inline field's limit on this predicate is 512 trace rows.** 512 rows
lands at 58413 deflated with 7122 bytes of headroom; 1024 rows lands at 74546,
which is 9011 over. There is no shape between them to try, because `num_vars`
is an integer. So a `registers mod` derivation past 512 rows cannot ride in the
input's spending proof field at all, compressed or not, and that is where
version 2 of `PredicateProposition` stops being an optimisation.

Rows are not the only axis: the doubled kernel is sixteen rows and 38 columns
and already costs 54546 deflated, so a wide, shallow predicate can reach the
wall as fast as a narrow, deep one. What the sweep pins down is the boundary
for one real shape, which is one more than was known before, not a formula.
Either way it is a hard boundary on what the input's proof field can carry, and
it should be stated as one rather than left as a compression ratio someone might
hope moves. The Modulus node has since built version 2, which carries a larger
proof in the block's own proofs section.

### The node's fixed inflate cap was below a real proof, and is gone

When this was measured, the node's `ProofCompression.MaxInflatedBytes` was
256 KiB, sized against the largest proof then measured, 140880 bytes. The
doubled `fibonacci` kernel proved at 269790 bytes raw. That was 7646 bytes over
the cap, so the node would have deflated the proof into the field successfully,
then refused to inflate it on the way back out.

The node has since removed that constant. It prices a spend by the inflated
length of its proof, counts the bytes as it inflates them, and stops at the most
that a block's cost limit can pay for.

## 2d. zkFOL 0.7.0 moves the real proofs again, in both directions

Measured on 2026-12-12 and 2026-12-13 after merging zkFOL 0.7.0, which moves the
zinc-plus pin from `66776a3` to `55bf115`. Both lines were measured on one host,
by the same test, each from dumps written by its own `analysis/dump_uairs.exs`:
Intel Xeon @ 2.30GHz, 4 cores, 15 GiB, Linux 6.18.44, rustc 1.91.0, cargo
release, gzip 1.12. The 0.5.0 figures reproduce the table of section 2c byte
for byte, so sizes carry between hosts as that section says they do.

| statement | cols 0.5.0 | cols 0.7.0 | raw 0.5.0 | raw 0.7.0 | gzip -9 0.5.0 | gzip -9 0.7.0 | inline on 0.7.0 |
|---|---:|---:|---:|---:|---:|---:|---|
| `hop(5)` | 12 | 10 | 161291 | 48206 | 19265 | 12845 | fits |
| `hop(16)` | 12 | 10 | 161291 | 48206 | 19023 | 13181 | fits |
| `hop(64)` | 12 | 10 | 161291 | 48206 | 18929 | 13077 | fits |
| `fibonacci(10000)` doubled mod 7919 | 38 | 71 | 269790 | 160363 | 54546 | 50742 | fits |
| `fibonacci(32)` registers | 6 | 11 | 65102 | 65849 | 28255 | 30048 | fits |
| `power(2^32)` | 7 | 12 | 67258 | 67997 | 29778 | 31161 | fits |
| `fibonacci(32)` registers mod | 8 | 25 | 96777 | 92943 | 33542 | 39302 | fits |
| `fibonacci(64)` registers mod | 8 | 25 | 104830 | 100812 | 39672 | 46180 | fits |
| `fibonacci(128)` registers mod | 8 | 25 | 116055 | 111853 | 48617 | 54845 | fits |
| `fibonacci(256)` registers mod | 8 | 25 | 130900 | 129138 | 58413 | 62542 | fits |
| `fibonacci(512)` registers mod | 8 | 25 | 148501 | 171163 | 74546 | 85404 | **over** |
| `fibonacci(1000)` registers mod | 8 | 25 | 148501 | 171163 | 79640 | 93941 | **over** |
| `fibonacci(2000)` registers mod | 8 | 25 | 176410 | 200936 | 95055 | 117404 | **over** |

What the table shows:

**The pointer statements got much smaller.** `hop` goes from 161291 bytes to
48206, and from about nineteen kilobytes deflated to about thirteen. The doubled
kernel goes from 269790 to 160363. Section 2c found it 7646 bytes over a fixed
256 KiB inflate cap. The node has since replaced that cap with what its cost
model can pay for, so that is now the bound to hold a proof against.

**Everything with a bounded value got wider.** 0.7.0 spells a bounded value in
four 8-bit limb columns, so `registers mod` commits 25 columns where it
committed 8, and the plain `registers` and `power` statements 11 and 12 where
they committed 6 and 7. Raw sizes move by a few percent either way up to 512
trace rows, and `registers mod` is 15% larger at 1024. Deflated sizes go up at
every length: for `registers mod` by 17% at 64 trace rows and 7% at 512.

**On `registers mod`, 512 trace rows is still the longest that fits, with less
room.** `fibonacci(256)`, the statement measured at 512 rows, deflates to 62542
bytes, 2993 under the field, where it had 7122 to spare. A longer derivation
fills more of the same 512 rows, so its proof compresses less and can go over
the field. That makes 512 rows an upper limit and not a guarantee. 1024 rows is
over on both lines.

The statements a Modulus contract makes are eight rows deep and behave like the
second group. Measured from `Zkfol.Contract.build/3` on both lines, same host,
deflated as a raw DEFLATE stream at level 9, which is how a spend carries one:

| contract spend | cols 0.5.0 | cols 0.7.0 | rule 0.5.0 | rule 0.7.0 | raw 0.5.0 | raw 0.7.0 | deflated 0.5.0 | deflated 0.7.0 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| vesting, continuing | 66 | 90 | 6345 | 10585 | 113225 | 96417 | 15729 | 20925 |
| vesting, no facts bound | 66 | 90 | 6345 | 10585 | 204689 | 187961 | 30101 | 35126 |
| whole value moved | 3 | 3 | 249 | 253 | 1236 | 1232 | 317 | 392 |
| one signature | 4 | 4 | 321 | 325 | 1268 | 1264 | 317 | 395 |
| signature or height | 6 | 10 | 657 | 1369 | 40203 | 39354 | 6446 | 6624 |
| escrow, released | 51 | 63 | 6441 | 8569 | 62917 | 59816 | 6834 | 8942 |

A contract's rule travels with every spend of it, so the rule column is paid
each time. Raw proofs are smaller on 0.7.0 for every row and deflated proofs are
larger for every row, which matters to a chain that prices the inflated length
and stores the deflated one.

## 3. Remaining levers, largest first

0. **The authors say the same thing, and name their fix.** ePrint 2026/855,
   section 2: "The large proof size is due in part to our choice of PCS/IOPP,
   which is based on the Brakedown/Ligero approach, known for large proof
   sizes. Ongoing work of ours is to design an IOPP based on WHIR and similar
   schemes, which produce smaller proofs." Their own Table 4 puts the PCS at
   162 KB of a 198 KB proof, 82%, which is the same split measured here. So the
   large win is upstream and already someone's project; the levers below are
   what is available without waiting for it.

1. **Merkle paths are not batched, and at our sizes they are most of the
   proof.** `open_merkle_trees_for_column_inner` calls
   `MerkleTree::prove(column_idx)` once per opening and writes each path
   whole, so 100 openings pay 100 independent paths into one tree.

   The wire cost is exact, from `PcsProverTranscript::write_merkle_proof`:
   each path is `leaf_index`, `leaf_count` and a sibling count as `u64`, then
   `h` blake3 hashes, so `3*8 + 32h` bytes, times `COLUMN_OPENINGS`. Against
   the measured totals at the balanced shape:

   | trace rows | h | Merkle bytes | measured proof | Merkle share |
   |-----------:|--:|-------------:|---------------:|-------------:|
   |        256 | 11 |        37600 |          63168 |     **60%** |
   |       1024 | 12 |        40800 |          90248 |         45% |
   |       4096 | 13 |        44000 |         140880 |         31% |
   |      16384 | 14 |        47200 |         238616 |         20% |
   |      65536 | 15 |        50400 |         430560 |         12% |

   A standard multiproof writes the union of the sibling nodes once, and drops
   the per-path headers with them. Simulated over 600 random draws of 100
   leaves at each height:

   | trace rows | now | batched | saved | of Merkle | of proof | new total |
   |-----------:|----:|--------:|------:|----------:|---------:|----------:|
   |        256 | 37600 | 12184 | 25416 | 68% | **40%** | 37752 |
   |       1024 | 40800 | 15256 | 25544 | 63% | 28% | 64704 |
   |       4096 | 44000 | 18392 | 25608 | 58% | 18% | 115272 |
   |      16384 | 47200 | 21560 | 25640 | 54% | 11% | 212976 |
   |      65536 | 50400 | 24760 | 25640 | 51% | 6% | 404920 |

   The saving is near constant at about 25.5 KB because the collisions are
   concentrated in the bottom levels, which is also why it is worth most on
   the small traces Modulus actually runs: 40% of a 256-row proof.

   It is not a local optimisation. Both `open_merkle_trees_for_column_inner`
   and its verifier counterpart write and read paths inline per column, so
   batching changes the PCS transcript format and both sides have to move
   together. That makes it an upstream change to
   `NethermindEth/zinc-plus`, not a patch we can carry.

2. **`CombR` is not the binding constraint, and narrowing it is not the lever.**
   An earlier entry here reasoned that `CombR = Int<6>` at 384 bits held about
   205 bits of value and suggested trying `Int<4>`. The reasoning was not
   testable and the suggestion was aimed at the wrong type.

   The prover carries its own overflow check on exactly this accumulation, so
   the question is answerable by running rather than arguing. Turned on across
   34 shapes, five trace lengths by every legal width by three cell widths, the
   combined-row check ("Addition overflow while combining rows across polys")
   never fires. What does fire is the IPRS encoder overflowing `Cw`, which is a
   different type in a different place, and is the subject of the section
   above.

   So `CombR` has headroom nothing has yet consumed, and whether it could be
   narrower is unanswered. It is also uninteresting: it would trim the combined
   row term, which at the balanced shape is not where the bytes are. The bytes
   are in the Merkle paths.

3. **`COLUMN_OPENINGS = 100` is exactly right. Leave it alone.**

   This entry has been wrong twice. It first guessed the count could fall to
   about 43. It then said the paper contradicted itself and the answer was
   unknowable without asking the authors. Neither was true, and the paper
   settles it.

   ePrint 2026/855 Theorem 6.2 gives the spot-check error as `(1 - beta)^C`,
   where `C` is the opening count and `beta` the proximity radius: Definition
   3.3 makes it a distance, agreement domains being the coordinate subsets of
   fractional size above `1 - beta` on which the word is a codeword. Theorem
   3.4 fixes how large `beta` may be, in terms of the code's relative distance
   `delta`, as the "1.5 Johnson bound":

   ```
   beta = 1 - (1 - delta + eps)^(1/3),        eps < 0.18
   ```

   The name follows from the exponent: the ordinary Johnson bound is
   `1 - rho^(1/2)`, and `1/3 = 1/(2 * 1.5)`. IPRS codes are MDS with
   `delta = 1 - k/n + 1/n`, so `1 - delta` is the rate.

   The alternative any Brakedown-style scheme can fall back on is the unique
   decoding radius, `delta/2`. Which of the two is larger, and so which gives
   the better soundness per opening, depends on the rate:

   | rate | delta | UDR | 1.5 Johnson | better | bits per opening | C for 100 bits |
   |-----:|------:|----:|------------:|:-------|-----------------:|---------------:|
   | 1/2 | 0.500 | 0.4375 | 0.2063 | UDR | 0.415 | 241 |
   | 1/4 | 0.750 | 0.3750 | 0.3700 | UDR | 0.678 | 148 |
   | **1/8** | 0.875 | 0.4375 | **0.5000** | **1.5 Johnson** | **1.000** | **100** |
   | 1/16 | 0.938 | 0.4688 | 0.6031 | 1.5 Johnson | 1.333 | 75 |

   They cross at a rate of about 1/4.24. That is the whole story, and it
   dissolves the apparent contradiction recorded here earlier. Section 2.5
   describes rate 1/8 with the 1.5 Johnson bound; footnote 9 describes rate
   1/4 with the unique decoding radius "since in this parameter regime the
   UDR leads to better performance than the 1.5 Johnson bound". Both are
   right. They are two configurations either side of the crossover, each
   taking the better bound.

   At our rate of 1/8 the bound is `beta = 0.5`, so each opening is worth
   exactly one bit and **`C = 100` buys exactly 100 bits**, which is the
   security target the paper states. The count is neither generous nor short.
   Cutting it costs a bit of security per opening removed.

   One caveat, and it is the only live question left here. `eps` is not free:
   it appears in the other error term as `n / (eps * |R|)`, so it is chosen to
   balance, and it eats into `beta`:

   | eps | beta | bits per opening | what C = 100 buys |
   |----:|-----:|-----------------:|------------------:|
   | 0.00 | 0.5000 | 1.000 | 100 bits |
   | 0.01 | 0.4870 | 0.963 | 96 bits |
   | 0.05 | 0.4407 | 0.838 | 84 bits |
   | 0.18 | 0.3269 | 0.571 | 57 bits |

   So the honest statement is that 100 openings buy 100 bits in the limit and
   somewhat fewer in practice, by an amount set by an `eps` the implementation
   picks rather than states. That is worth asking the authors. It is not a
   reason to touch the constant, which can only go up.

   Reading note: the extracted text of Theorem 3.4 shows the condition as
   `beta > (1 - delta + eps)^(1/3)`. Taken literally that is backwards, since a
   larger `beta` admits more agreement domains and makes MCA harder, and it
   would let `beta` approach 1 for free. Read as the complement above, the
   theorem, the bound's name, and footnote 9's rate-1/4 remark all agree, and
   `C = 100` lands exactly on the paper's own 100-bit target. That is three
   independent checks, but it is still a reading of a dropped symbol rather
   than the symbol itself.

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
2025/316) as the candidate. This repository runs Zinc's successor, Zinc+, as its
default prover, so the paper contains no unclaimed size win for it.

Its Remark 6.2.1 cost model is still worth reading against the numbers above,
because it is the same shape: rows are cheap, width costs, and width is
bounded by the count of distinct deduplicated calls. Its one genuinely
size-relevant proposal is Section 5.2, checking recognised built-ins
(bitwise expansion, range checks on pointers) natively instead of as in-circuit
validity predicates. That shrinks the trace at a stated cost in zero
knowledge, and Section 5.2 ends by calling the practice future work.
