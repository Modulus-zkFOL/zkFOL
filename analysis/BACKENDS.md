# zkFOL Plus - Zinc+, Plonky3, Stwo and halo2 Measured on Real Statements

Backend study, 21 December 2026

*Since this study, zkFOL Plus has added the provers recommended here, beside Zinc+: Plonky3 over
Goldilocks or KoalaBear, with Stwo and halo2 as backups. It has also added Binius64, which Section 6
set aside, to prove over a binary field. Their crates are in `native/`. All four take the P13 shape,
which the compiler calls `:split`, with every column's bound in the statement, and prove at 100 bits
of security or more. Plonky3 and halo2 hide the numbers in the witness when asked, and the bounds of
such a proof come from the program and not from the witness, as Section 4.1 asks. Plonky3 is now the
default, and Zinc+ is the only prover the Modulus testnet uses. The [README](../README.org) has the
timings of the provers in this repository.*

*What follows is the study as it was made on 21 December 2026, on its own prototypes. Passages that
say "since the study" were added on 23 December 2026, and no measured figure was changed.*

This study asks which maintained provers could carry zkFOL at Zinc+'s speed or better, soundly, and
ideally with zero knowledge. It ran nine real zkFOL statements, from 8 to 8,192 rows, on Plonky3,
Stwo and halo2 beside Zinc+ on one machine, aimed 765 forged proofs at them, and ends in a
recommendation. When it was made, zkFOL and the Modulus testnet proved on Zinc+ alone, without zero
knowledge.

**Conventions.** Labels: [E] executed in this study, [S] read in a source (file and line at a named
commit, or a URL with its fetch date), [A] argued here. Every measured figure carries an environment
tag, defined in Appendix A: **Q** is the benchmark's quiet window of 21 December 2026 and is used for
every comparison table; **L** marks earlier runs by the prototypes on the same machine under
load; **R** marks the study's own review checks later on 21 December 2026; **P** is the stage-2
environment. All four are one shared KVM guest: Intel Xeon @ 2.30 GHz
(family 6, model 167), 4 vCPUs, AVX-512, 15.7 GiB RAM, Ubuntu 24.04.5, Linux 6.18.44. Figures from
papers and project pages are quoted as published and marked [S]; none of them is ours. **Stage 2**
is the finite-field study that preceded this one, [FINITE_FIELDS.md](FINITE_FIELDS.md) in this
folder. **P13** is the stage-2 shape (one constraint per top-level conjunct, plus clause selector
columns); **B** is zkFOL 0.7.0's emission (one constraint, the whole Figure 2 polynomial of Gabbay
and Mendelsohn's *Integer SNARKs for First-Order Logic*). zkFOL files are cited by their path in
this repository, now called zkFOL Plus, at a named commit, and "zkFOL main" is its main branch.
Files of Plonky3, Stwo and halo2 are cited at the commit or release named. Everything else the study
produced (benchmark logs, the prototype and survey reports, the port layer, the review checks) is
cited as **working files**: the study's working files, available from the zkFOL Plus maintainers on
request. "The survey" is the study's survey report among them. Proof sizes are in kB of 1,000 bytes.
The glossary is Appendix C.

---

## 1. Recommendation

In short: Plonky3 and Stwo prove zkFOL's longest real statement 4x to 20x faster than Zinc+ on four
threads at the proven settings recommended here, privacy included (1.7x to 14x per core, Section
2.4), and refused every forgery we built. Plonky3 adds zero knowledge inside the same prover, so the
study recommends it to replace Zinc+. Two preconditions come first. One has been met since the
study: zkFOL Plus emits the stage-2 P13 shape for its field provers (Section 5.1). The other is
where private proofs travel on chain, which is still an open design decision for the project,
because one private Plonky3 proof on Goldilocks at proven settings, for a 1,024- to 8,192-row
statement, is 413 to 532 kB: far past the 65,535-byte input field, it would travel in the block's
proofs section, which holds three of the largest (Section 2.8). halo2, a slower third backend with
proofs of 6 to 29 kB, is the measured way to carry private proofs inline, about 50 to a block.

**Recommended: Plonky3 in place of Zinc+, on the Goldilocks field by default.** [E, env Q; S; A]
- **Fast.** On P13 `regs_mod_8000` (8,192 rows) at 100 proven bits it proves in 68 ms on four
  threads against Zinc+'s 898 ms (13x faster), and in 224 ms with zero knowledge on (4x). Per core
  the lead is smaller, because Zinc+ gains nothing from extra threads: on one thread at default
  settings Goldilocks is 4.5x faster without privacy and 1.8x with it (Table 3); at the
  recommended setting, private and proven, it took 537 ms on one thread against Zinc+'s 890 to
  969 ms, 1.7x to 1.8x [E, env R]. Plan capacity on the per-core figures. On 8- to 128-row
  statements, private and at proven settings, it takes 26 to 44 ms on four threads, the band Zinc+
  occupies without privacy (24 to 40 ms). It verifies in 3 to 7 ms against Zinc+'s 26 ms.
- **Covers all nine statements in the P13 shape**, which zkFOL Plus has emitted for its field provers
  since the study (Section 5.1 item 1). Goldilocks proves every one of them there. On zkFOL 0.7.0's B
  emission it holds six of nine, and on B with privacy it is slower than Zinc+ per core (Section
  2.6). KoalaBear is 1.5x to 2x faster again on P13 but holds seven of the nine P13 statements
  without new limb arithmetic. With the study's adapter it keeps 100 proven bits only on traces below
  about 2^15 rows with privacy, and the prover in this repository goes further (Section 3.4).
- **Private on demand**, inside the same prover. Plonky3 calls its hiding statistical and leaves the
  composition argument to the caller; that argument is ours to write (Section 4).
- **Sound in every test**: the verifier refused 147 of 147 applicable forgeries, with zero knowledge
  off and on. With privacy on, proven parameters cost 0.93x to 1.16x prover time where they ran
  (env Q; without privacy the ratios scatter from 0.6x to 1.7x with grinding draws, and an earlier
  loaded run measured up to 2.0x) and 1.9x to 2.5x proof size on P13, up to 3.0x on B.
- **Fits zkFOL**: pure Rust, MIT or Apache-2.0, in-process like today's NIF. It needs a newer stable
  toolchain than the NIF's pinned rustc 1.91.0, on which commit `0d80373` does not build (`p3-util`
  uses the library feature `maybe_uninit_slice`, unstable there) [E, env R]; every figure here used
  1.97.0.
- **Conditions**: pin commit `0d80373`, which has the 24 to 26 October 2026 soundness fixes that
  release 0.9.0-rc.2 lacks; budget an external review of `batch-stark`, `lookup`, the hiding PCS and
  `p3-security`, which postdate the only audit in Plonky3's repository (Least Authority, July 2024);
  watch upstream, which has had no commit since 26 October 2026 (8 weeks, against 4 months for
  Zinc+ upstream), and tie the choice to a set date (below). Older Plonky3 lines run in production
  (SP1 on its own 0.4.3 fork, OpenVM pinned to 0.4.3) and Miden VM builds on 0.8.0; the commit and
  crates the port uses have no production record we found [S: survey Section 4.1].

**Recommended: Stwo as the second backend.** At conjectured settings it was the fastest measured
(37 ms on four threads), within noise of Plonky3 KoalaBear (43 ms); at the proven settings
recommended here it takes 72 ms (12x Zinc+ on four threads), slower than KoalaBear (46 ms) and level
with Goldilocks (68 ms); per core at default settings it leads KoalaBear by 1.2x [E, env Q]. It has
the most active upstream: 372 commits by 15 authors in 90 days in StarkWare's proving monorepo
(core, Cairo and circuits), whose prover StarkWare runs in production [E; S]. It has no zero
knowledge in its core (the study's blinding mode is not proven zero knowledge), holds seven of nine
P13 statements (Mersenne31 only), needs a nightly toolchain for the prover and has no published core
audit [S]. Keep its adapter in CI against the port layer.

**Recommended: a set date for the upstream question** [A]. If Plonky3 has no upstream commit and no
0.9.0 final release by a set date (say 31 March 2027), move the default prover to Stwo. Privacy then
survives through halo2, which keeps the private proofs, or through masking built into Stwo (2 to 4
weeks plus checking the written proof, Section 4.3); the study's blinding mode is not proven zero
knowledge.

**Recommended: halo2 (zcash, IPA over Pasta) for private proofs that must go on chain.** Its proofs
are 6.4 to 28.6 kB for every statement, the only candidate inside the 65,535-byte input proof field;
zero knowledge is always on, with the strongest claim of the three; it needs no trusted setup; and
its verifier paths were audited in July 2026 [E, env Q; S]. On four threads it proves 5.5x slower
than Zinc+ at 8,192 rows and 9x to 24x slower on 8- to 128-row statements (0.2 to 1 s); on one
thread it is 13x to 15x slower on `regs_mod`. That suits 8-row contract spends and not long
derivations [E, env Q; A].

**Make the backend replaceable.** The shared port layer (statement loader, program evaluator, field
planner, integer reference checker, mutation suite) carried three unlike backends with one semantics
and identical verdicts [E]. As zkFOL's backend boundary it turns the next backend change into an
adapter of 1,400 to 2,400 lines rather than a rewrite. Since the study, this repository has such a
layer, `native/zkfol_field`, which its four field provers share.

**Where proofs live on chain comes first; private Plonky3 as the default depends on it.** This is an
open design decision for the project. Zinc+'s raw proofs already exceed the inline field; zkFOL
deflates them, and `registers mod` fits only up to 512 rows [S: `analysis/PROOF_SIZE.md` 2d]. The
fast candidates' P13 proofs are 32 to 165 kB at default settings and 72 to 524 kB at proven
settings or with zero knowledge (medians) [E, env Q]. A proof too large for the input field
travels under the node's proposition version 2, live on the testnet, in the block's `BlockProofs`
section, which does not count against the 512 KiB block-size limit and is capped at 2,048,576
bytes [S: modulus-node `ergo-core/src/main/scala/org/ergoplatform/modulus/BlockProofs.scala:20-27,
78-90` at `3ab2494`]. One private Goldilocks proof of 1,024 to 8,192 rows at proven settings is
79% to 101% of 512 KiB [E, env Q], and three of the largest fit in one block's proofs section
(2,048,576 / 531,762), subject to the block cost limit. A blowup of 8 still leaves about 340 kB at
about 3x the prover time [E, env R]. The routes: halo2 for every private proof that goes on chain;
private Plonky3 proofs in the proofs section, kept off chain, or wrapped (Section 4.4); or a
measured deflate of STARK proofs into the input field (not measured; the node now caps an inflated
proof at what its cost model can pay for [S: `PROOF_SIZE.md` 2d]). Without privacy, Goldilocks
proofs at proven settings are 237 to 316 kB.

| recommended use | backend | field | zero knowledge | prove ms at 8,192 rows, 4 threads (Zinc+: 898) | proof kB (Zinc+: 356) |
|---|---|---|---|---|---|
| default prover | Plonky3 | Goldilocks | optional | 68 off, 224 on | 316 off, 524 on (largest 532) |
| fastest, cells fit 31 bits, shorter traces (Section 3.4) | Plonky3 | KoalaBear | optional | 46 off, 125 on | 284 off, 488 on |
| hedge, non-private speed | Stwo | Mersenne31 | blinding mode, not proven | 72 (37 at conjectured settings) | 249 (165) |
| private proofs on chain | halo2 (zcash) | Pallas | always | 4,911 | 9.7 |

All [E, env Q]: P13 `regs_mod_8000`, 4 threads; the STARK rows at 100 proven bits unless marked,
halo2 at about 127 bits (discrete log). On one thread (Table 3, default settings) Zinc+ takes
924 ms, Plonky3 Goldilocks 204 ms off and 527 ms on (537 ms on at proven settings [E, env R]),
KoalaBear 79 and 267 ms, Stwo 66 ms and halo2 12.1 s.

**What it would take** [A, Section 5], estimated before any of it was built: Plonky3 on Goldilocks,
about 7 to 14 engineer-weeks plus an external review; the halo2 lane for private proofs on chain, 2
to 3 engineer-months plus an audit of its circuit layer; Stwo kept warm, days; Stwo promoted, 2 to 4
engineer-months plus 1 to 2 for limb arithmetic and proven zero knowledge. Section 5.1 says what has
been built since.

---

## 2. Measured comparison against Zinc+

### 2.1 How the numbers were taken

[E, env Q] The benchmark ran every backend on the same dumps: real zkFOL statements with their
witnesses, as zkFOL's native bridge receives them. It waited for the 1-minute load to fall below 1.0
(it read 0.39 when timing started), then ran an ABBA schedule so that drift hits every backend alike.
Each configuration ran as separate processes with 2 warm-ups. The P13 `regs_mod` sweep at 4 threads
has 30 repetitions from 6 processes per configuration (24 for halo2 with zero knowledge); other
configurations have 10 (8 for halo2). Foreign CPU use averaged 1.9% of one CPU; hypervisor steal
averaged 8.2% (peak 16%) and moved some fast configurations by up to 1.5x between processes, so
differences below about 1.5x between Stwo and Plonky3 on the 31-bit fields decide nothing. In all:
247 configurations, 3,908 repetitions, every honest repetition verified. Tables give medians, with
the interquartile range in brackets where it matters.

Toolchains: rustc 1.91.0 for Zinc+ (the NIF's pin), 1.97.0 for Plonky3 and halo2, 1.102.0-nightly
(2026-12-16) for Stwo. Native rebuilds of Zinc+ and halo2 changed prove time by 0.91x to 1.08x, so
the mixed build flags do not bias the comparison [E, env Q]. Zinc+'s AVX-512 `simd` feature, which
the NIF's build leaves off, changes prove time by 0.95x to 0.99x on this host: 849 against 890 ms on
one thread and 914 against 924 ms on four, with identical 356,226-byte proofs (review check, 10
repetitions each, rustc 1.91.0) [E, env R].

What each figure includes [S: benchmark report Section 2.4, working files]: Zinc+'s verify time
includes its parameter setup; Plonky3's prove time includes its lookup layout; Stwo's verify time
rebuilds the preprocessed tree from the statement; halo2's prove time excludes per-shape parameter
and key generation (49 ms to 2.6 s on four threads and up to 5.6 s on one, once per statement
shape, env Q) and its verify time excludes the verifying key.

Security settings are of different kinds (Section 3.4). "Proven" means 100 bits under proven
(Johnson-bound or unique-decoding) bounds, with the LogUp, DEEP-ALI and batching terms counted.
"Conj." differs by backend. On Plonky3 it is the random-words conjecture that ePrint 2025/2010
proposes in its Section 1.5: unproven, and the paper advises proven bounds for deployment [S:
`uni-stark/src/security.rs:388-392`, `security/src/fri.rs:117-136` at `0d80373`]. On Stwo
(`conj100`) it is the capacity-style formula pow + log_blowup x queries [S:
`crates/stwo/src/core/fri.rs:118-120` at `27d1eff`], which rests on the up-to-capacity conjecture
that 2025/2010 showed false in general, and which StarkWare itself now discounts (it rates its own
117-formula-bit setting at about 96 bits). Zinc+'s 100 bits count only the column-opening term: 100
openings at inverse rate 8 under the 1.5 Johnson bound, with the other terms not computed [S: zkFOL
`native/zkfol_zinc_plus/src/config.rs:68-78` at `738a0a3`]. Zinc+'s 100 and the STARKs' proven 100
are therefore not the same quantity. Compare on the proven rows.

### 2.2 The main statement

Table 1 [E, env Q]. P13 `regs_mod_8000` (8,192 rows, Fibonacci by registers modulo 7,919 with
guards), 4 threads. BabyBear results match KoalaBear's within noise and are in the benchmark tables
(working files).

| backend | field | zero knowledge | security | prove ms, median [IQR] | verify ms | proof kB | against Zinc+ |
|---|---|---|---|---|---:|---:|---:|
| Zinc+ | integers | none | 100, opening term only | 898 [876, 919] | 26.4 | 356.2 | 1.0x |
| Plonky3 | KoalaBear | off | 101 conj. (59 proven) | 42.9 [39.3, 44.5] | 2.23 | 143.5 | 20.9x |
| Plonky3 | KoalaBear | off | 100 proven | 45.7 [43.2, 48.5] | 3.29 | 284.3 | 19.7x |
| Plonky3 | KoalaBear | on | 101 conj. | 124 [118, 132] | 3.13 | 236.0 | 7.2x |
| Plonky3 | KoalaBear | on | 100 proven | 125 [124, 133] | 4.78 | 488.0 | 7.2x |
| Plonky3 | Goldilocks | off | 101 conj. (59 proven) | 89.3 [78.4, 91.7] | 3.20 | 154.7 | 10.1x |
| Plonky3 | Goldilocks | off | 100 proven | 68.3 [64.3, 73.3] | 4.91 | 315.7 | 13.1x |
| Plonky3 | Goldilocks | on | 101 conj. | 220 [211, 229] | 4.31 | 251.1 | 4.1x |
| Plonky3 | Goldilocks | on | 100 proven | 224 [204, 231] | 7.28 | 524.0 | 4.0x |
| Stwo | Mersenne31 | off | 100 conj. (42 unique dec.) | 37.3 [35.0, 39.0] | 4.00 | 164.7 | 24.1x |
| Stwo | Mersenne31 | off | 100 proven | 71.9 [70.0, 73.3] | 6.22 | 249.1 | 12.5x |
| Stwo | Mersenne31 | blinding | 100 conj. | 72.5 [70.3, 74.6] | 4.77 | 190.0 | 12.4x |
| Stwo | Mersenne31 | blinding | 100 proven | 150 [145, 153] | 8.10 | 279.3 | 6.0x |
| halo2 | Pallas | always | about 127 (discrete log) | 4,911 [4,580, 5,136] | 28.6 | 9.7 | 0.18x |

Reading it [A]:
- On four threads Plonky3 and Stwo prove 4x to 24x faster than Zinc+ in every setting (4x to 20x at
  proven settings), privacy included, and verify 3x to 12x faster; per core the lead is 1.7x to 14x
  (Section 2.4). halo2 proves 5.5x slower on four threads (13x on one) and verifies about as fast
  as Zinc+.
- Goldilocks at proven security (68 ms) beat its conjectured setting (89 ms). Plonky3's 16-bit query
  grinding costs 10 to 20 ms on Goldilocks, and with zero knowledge off the transcript is
  deterministic, so each configuration pays one fixed grinding draw on every repetition; the
  conjectured setting's draw was the expensive one. Without grinding it takes 66 ms [E, env Q,
  grinding diagnostic].
- Proven parameters double Plonky3's proofs (284 to 524 kB), and with zero knowledge on they exceed
  Zinc+'s 356 kB. Section 2.8 reads this against the node's limits.

### 2.3 Scaling with trace length

Table 2 [E, env Q]. P13 `regs_mod` at 1,024 to 8,192 rows, 4 threads, prove ms (medians of 30; 24
for halo2). "Exponent" is the least-squares slope of log time against log rows.

| backend | 1,024 | 2,048 | 4,096 | 8,192 | exponent | against Zinc+ at 1,024 / 8,192 |
|---|---:|---:|---:|---:|---:|---|
| Zinc+ (100 bits, opening term only) | 157 | 253 | 471 | 898 | 0.84 | 1x / 1x |
| Plonky3 KoalaBear, off, conj. | 12.1 | 20.4 | 26.4 | 42.9 | 0.58 | 12.9x / 20.9x |
| Plonky3 KoalaBear, on, conj. | 26.6 | 40.6 | 71.0 | 124 | 0.75 | 5.9x / 7.2x |
| Plonky3 Goldilocks, off, proven | 19.8 | 24.5 | 40.2 | 68.3 | 0.61 | 7.9x / 13.1x |
| Plonky3 Goldilocks, on, proven | 39.7 | 69.4 | 123 | 224 | 0.83 | 3.9x / 4.0x |
| Stwo, off, conj. | 13.5 | 18.1 | 23.1 | 37.3 | 0.48 | 11.6x / 24.1x |
| Stwo, off, proven | 20.7 | 27.5 | 40.8 | 71.9 | 0.60 | 7.6x / 12.5x |
| Stwo, blinding, conj. | 16.9 | 26.2 | 37.5 | 72.5 | 0.68 | 9.3x / 12.4x |
| halo2, always | 895 | 1,553 | 2,768 | 4,911 | 0.82 | 0.18x / 0.18x |

At these sizes the STARK provers are partly fixed-cost, so their lead widens with length; nothing
was measured beyond 8,192 rows, and the slopes should not be extrapolated far [A]. The ratios are on
four threads; Section 2.4 gives them per core.

### 2.4 Per core

Zinc+, built with the NIF's `parallel` feature, gains nothing from 4 threads (924 ms on one thread,
898 ms on four; on the B shape one thread is 1.5x faster, 1,345 against 2,017 ms) [E, env Q]. Its
parallel path spends about three CPUs for no speedup: at 8,192 rows on four threads its CPU time is
3.0x to 3.15x its wall time, 22% to 27% of it in the kernel, against 0.94x to 0.98x and 5% to 8% on
one thread [E, env Q: per-process records, working files; as built]. This study did not tune
it. A node proving many statements at once runs one per core, so the one-thread comparison is the
fair one for that use, and capacity should be planned on the per-core figures [A].

Table 3 [E, env Q]. One thread, prove ms (10 repetitions; 8 for halo2), default security settings.

| statement | Zinc+ | Plonky3 KoalaBear | Plonky3 Goldilocks | Stwo | halo2 (always ZK) |
|---|---:|---:|---:|---:|---:|
| P13 `regs_mod_8000`, ZK off | 924 | 78.7 (11.7x) | 204 (4.5x) | 66.1 (14.0x) | 12,110 (0.08x) |
| P13 `regs_mod_8000`, ZK on | (none) | 267 (3.5x) | 527 (1.8x) | 154 (6.0x) | as above |
| P13 `regs_mod_1000`, ZK off | 131 | 17.6 (7.4x) | 46.8 (2.8x) | 12.3 (10.6x) | 1,956 (0.07x) |
| P13 `regs_mod_1000`, ZK on | (none) | 38.2 (3.4x) | 80.7 (1.6x) | 21.7 (6.0x) | as above |

Ratios with zero knowledge on compare against Zinc+ without it, since Zinc+ has no such mode. At
the recommended setting (Goldilocks, 100 proven bits, zero knowledge on), P13 `regs_mod_8000` took
537 ms on one thread (median of 7) against Zinc+'s 890 and 969 ms in two runs of the same session,
1.7x to 1.8x [E, env R: one-thread and `simd` review logs, working files].

### 2.5 Small statements

Table 4 [E, env Q]. P13, 4 threads, prove ms / verify ms / proof kB, medians of 10 (8 for halo2),
default security settings. "n/s": the field cannot hold the statement (Section 2.7).

| statement (rows) | Zinc+ | Plonky3 KB | Plonky3 KB, ZK | Plonky3 GL | Plonky3 GL, ZK | Stwo | Stwo, blinding | halo2 |
|---|---|---|---|---|---|---|---|---|
| `fib_doubled_mod_10000` (16) | 39.8 / 5.4 / 166 | 10.4 / 1.6 / 68 | 23.7 / 2.2 / 111 | 20.1 / 1.9 / 86 | 35.7 / 2.5 / 129 | 12.4 / 1.7 / 135 | 17.2 / 1.9 / 137 | 968 / 5.2 / 28.6 |
| `sudoku_9x9` (16) | 33.2 / 3.4 / 145 | 37.3 / 1.1 / 76 | 31.6 / 1.9 / 92 | 37.8 / 1.2 / 91 | 43.4 / 2.1 / 99 | 6.5 / 1.1 / 32 | 11.5 / 1.9 / 112 | 307 / 2.8 / 12.4 |
| `hopped_64` (8) | 24.2 / 4.4 / 317 | 7.0 / 1.3 / 90 | 17.6 / 1.8 / 93 | 19.3 / 1.8 / 112 | 26.1 / 2.0 / 101 | 8.4 / 1.4 / 91 | 11.0 / 1.4 / 96 | 472 / 3.5 / 16.0 |
| `power_2p32` (64) | 25.3 / 4.2 / 72 | n/s | n/s | 21.9 / 1.2 / 47 | 28.4 / 1.8 / 86 | n/s | n/s | 222 / 2.4 / 6.4 |
| `fib_regs_89` (128) | 26.6 / 3.5 / 78 | n/s | n/s | 18.1 / 1.5 / 89 | 24.6 / 1.8 / 91 | n/s | n/s | 317 / 2.7 / 9.3 |

On small statements the STARK candidates take 6 to 50 ms against Zinc+'s 24 to 40 ms (BabyBear,
not shown, sets the top of that range); Stwo is fastest (`sudoku_9x9` in 6.5 ms), and Plonky3's
sudoku carries 115 periodic columns that set its fixed cost [E, env Q; S: Plonky3 prototype
report Section 7, working files]. Plonky3 on Goldilocks with zero knowledge and proven
parameters takes 26.5 to 43.8 ms on these five statements [E, env Q].

### 2.6 The B shape

Table 5 [E, env Q]. B shape, prove ms on 4 threads, with 1 thread in brackets where measured;
default security settings. Only Zinc+, Plonky3 on Goldilocks and halo2 hold the B `regs_mod`
statements at all.

| statement | Zinc+ | Plonky3 GL | Plonky3 GL, ZK | halo2 | B against P13 on the same backend, 4 threads |
|---|---:|---:|---:|---:|---|
| `regs_mod_1000` | 257 (180) | 42.8 (95.1) | 142 (339) | 1,040 (2,478) | Zinc+ 1.6x (1.4x on one thread), Plonky3 1.7x, halo2 1.2x |
| `regs_mod_8000` | 2,017 (1,345) | 212 (510) | 963 (2,328) | 6,231 (16,013) | Zinc+ 2.2x (1.5x on one thread), Plonky3 2.4x (4.4x with ZK), halo2 1.3x |
| `sudoku_9x9` | 34.7 | 34.6 | 60.7 | 255 | about 1x (Plonky3 with zero knowledge 1.4x) |
| `hopped_64` | 26.1 | 17.9 | 39.8 | 442 | about 1x (Plonky3 with zero knowledge 1.5x) |

Zinc+ is faster on one thread than on four on this shape, so its best B times are 180 and 1,345 ms.
Against those, Plonky3 Goldilocks on four threads is 4.2x and 6.4x faster without zero knowledge and
1.3x and 1.4x with it; thread for thread it is 1.9x and 2.6x faster without zero knowledge and 1.9x
and 1.7x slower with it [E, env Q]. P13 is the cheaper shape on every backend, Zinc+ included; under
zero knowledge on Plonky3 the B shape's degree forces a larger blowup [E, env Q].

### 2.7 Coverage

Which statements each backend proves [E: every "yes" proved and verified in every repetition; every
"no" refused by the adapter with the planner's reason; S: the port layer's plan summary, working
files].

| statement (rows) | Zinc+ | Plonky3 KoalaBear, BabyBear | Plonky3 Goldilocks | Stwo Mersenne31 | halo2 Pallas |
|---|---|---|---|---|---|
| P13 `regs_mod_1000` to `8000` (1,024 to 8,192) | yes | yes (top limbs narrowed) | yes | yes (narrowed) | yes |
| P13 `fib_doubled_mod_10000` (16) | yes | yes (narrowed) | yes | yes (narrowed) | yes |
| P13 `sudoku_9x9` (16) | yes | yes | yes | yes | yes |
| P13 `hopped_64` (8) | yes | yes (narrowed) | yes | yes (narrowed) | yes |
| P13 `power_2p32` (64), `fib_regs_89` (128) | yes | no: 33- and 62-bit cells | yes | no: 33- and 62-bit cells | yes |
| B `regs_mod` x4, `hopped_64` | yes | no: the root wraps (52 to 68 bits) | yes (narrowed) | no | yes |
| B `sudoku_9x9` | yes | yes | yes | yes | yes |
| B `fib_doubled_mod_10000`, `power_2p32`, `fib_regs_89` | yes | no | no: roots of 136 to 250 bits | no | yes |
| `fib_doubled_10000` (6,942-bit cells, no dump) | at its 7040-bit tier (stage 2; not run here) | no | no | no | no |

"Narrowed" means the planner range-checks the top 8-bit limb of each 32-bit natural to 1 bit, which
keeps the natural's spelling below a 31-bit prime (Section 3.1). Zinc+ proves over the integers, so
field limits do not apply to it.

### 2.8 Proof size against the node's limits

The Modulus node carries a zkFOL proof in one of two places, as the version byte of its
proposition says [S: modulus-docs `overview/boxes-predicates-and-proofs.md`, "Three ways to carry
the proof"]. Versions 1 and 3 carry it in an Ergo input's spending proof field, raw or deflated,
which holds 65,535 bytes inside a block capped at 512 KiB (524,288 bytes); both are consensus
parameters [S: zkFOL `native/zkfol_zinc_plus/src/measure.rs:3-6` at `738a0a3`]. Version 2, live on
the testnet, carries it in the block's `BlockProofs` section and names it in the input by its
digest. The node sizes a block by its transactions alone, so that section does not count against
the 512 KiB limit; it is capped at 2,048,576 bytes [S: modulus-node
`ergo-core/src/main/scala/org/ergoplatform/modulus/BlockProofs.scala:20-27, 78-90` at `3ab2494`].
zkFOL deflates Zinc+ proofs (1.9x to 10.8x on real predicates), and `registers mod` fits inline
only up to 512 rows [S: `analysis/PROOF_SIZE.md` 2c, 2d].

Table 6 [E, env Q; sizes are deterministic except with zero knowledge, where the largest of the
repetitions is used for the fit count]. Raw proof sizes, kB.

| backend, setting | `regs_mod_1000` | `regs_mod_8000` | five small P13 statements | proofs fitting 65,535 B, of those measured | per 512 KiB transactions section at 8,192 rows |
|---|---:|---:|---|---|---:|
| Zinc+ (raw, before zkFOL's deflate) | 180.0 | 356.2 | 72 to 317 | 0 of 18 | 1 |
| Plonky3 KoalaBear, conj., ZK off | 101.9 | 143.5 | 68 to 90 | 1 of 8 (B sudoku) | 3 |
| Plonky3 KoalaBear, proven, ZK on | 372.1 | 488.0 | (failed closed: padding bug, Section 7) | 0 of 5 | 1 |
| Plonky3 Goldilocks, conj., ZK off | 114.1 | 154.7 | 47 to 112 | 5 of 15 | 3 |
| Plonky3 Goldilocks, proven, ZK off | 237.3 | 315.7 | 91 to 238 | 1 of 15 | 1 |
| Plonky3 Goldilocks, proven, ZK on | 412.9 | 524.0 (largest 531.8) | 172 to 291 | 0 of 15 | 0 to 1 |
| Stwo, conj., off | 113.7 | 164.7 | 32 to 135 | 2 of 8 | 3 |
| Stwo, proven, blinding | 205.2 | 279.3 | 180 to 232 | 0 of 8 | 1 |
| halo2, always ZK | 10.7 | 9.7 | 6.4 to 28.6 | 18 of 18 | 53 |

Reading it [A]:
- At 8,192 rows the STARK proofs are 2.2x to 2.5x smaller than Zinc+'s at default settings, and
  0.8x to 1.5x its size at proven settings with zero knowledge. Plonky3 on Goldilocks with proven
  parameters and zero knowledge is 79% to 101% of 512 KiB at 1,024 to 8,192 rows (412.9 kB median
  at 1,024 rows, 531.8 kB the largest at 8,192). The last column compares sizes with the 512 KiB
  transactions section; a proof over 65,535 bytes travels in the proofs section instead, and three
  of the largest fit in one block's proofs section (2,048,576 / 531,762), subject to the block cost
  limit.
- STARK proofs consist of hashes and field elements and are unlikely to deflate as well as Zinc+'s,
  whose integers carry mostly zero high limbs [S: `PROOF_SIZE.md` 2b]; their compression was not
  measured.
- Larger blowup trades prover time for size, down to a floor. Goldilocks, proven, zero knowledge on,
  P13 `regs_mod_8000`, 4 threads, medians of 3: 525 kB in 158 ms at blowup 2, 368 kB in 271 ms at
  4, 340 kB in 489 ms at 8 and 337 kB in 989 ms at 16 [E, env R: blowup sweep, working files].
  A private proof at proven settings stays near two thirds of 512 KiB. On KoalaBear with privacy,
  blowups of 8 and 16 cannot reach 100 proven bits at all (Section 3.4). An early KoalaBear sweep
  without privacy, at conjectured settings and before the planner's bounds existed, gave 68 kB at
  blowup 8 [E, env L]; it does not carry over to private proven proofs.
- Only halo2 makes every measured proof fit inline, with room for about 50 proofs per block.

### 2.9 Memory

Peak resident memory per prover process at P13 `regs_mod_8000` [E, env Q]: Zinc+ 251 MB, Plonky3
35 to 41 MB (61 to 71 MB with zero knowledge), Stwo 23 MB (41 MB with blinding, 66 to 123 MB at
proven settings), halo2 467 MB. At 1,024 rows, across settings: Zinc+ 38 MB, Plonky3 11 to 18 MB,
Stwo 9 to 23 MB, halo2 72 MB.

### 2.10 Published figures, for orientation only

These are other people's measurements on other machines and workloads [S, as cited in the
survey, working files]; they are not comparable with Tables 1 to 6.
- StarkWare's S-two book (run 2025-07-03, 48-CPU AMD EPYC-Rome, Cairo programs): Fibonacci n = 2^20
  in 18.6 s on S-two against 54.4 s (Jolt), 72.0 s (SP1), 306.4 s (RISC Zero), 320.1 s (OpenVM).
- Miden VM (Plonky3 components, one worker, Apple M4 Pro): 2^14 cycles in 1.04 s, 2^16 in 2.42 s,
  154 KiB proofs.
- Zinc+ (ePrint 2026/855 abstract): 7 SHA-256 compressions plus the MSM part of an ECDSA
  verification in 40.6 ms prove, 7.0 ms verify, 198 KB, MacBook Air M4, without zero knowledge.
- SNARK wraps and Groth16 proving: OpenVM's Halo2 wrap in 8.1 s on one RTX 5090 (2026-07-10);
  Groth16 provers took 15 to 50 s on 8 to 32 vCPUs for a circuit of about 2 million constraints
  (Base, 2025-09-02).

### 2.11 Not measured

Traces beyond 8,192 rows; dedicated (unshared) hardware; Modulus contract spends on any candidate;
compression of candidate proofs; Plonky3 on Mersenne31 (circle PCS); Plonky3 with tables shared
across several AIRs; OpenVM's STARK backend, UltraHonk, any zkVM and any wrap (not built); the
candidates behind a Rustler NIF or behind the node's C entry point; zero-knowledge distinguishing
tests on any backend; one-thread runs of the small statements; verifier memory. Since the study, the
provers in this repository have been timed through their NIFs, on the 8,192-row benchmark and on a
contract-sized rule, and run on traces of up to 1,048,576 rows ([README](../README.org)).

---

## 3. Soundness

### 3.1 What a field port must add, and why

Zinc+ checks zkFOL's integer identities modulo a 256-bit prime drawn after the commitments, so
zkFOL's integer meaning carries over for the cells that lookups or booleanity make integral, and
for the rest is still to be checked statement by statement [S: `FINITE_FIELDS.md` Section 3.1]. A
fixed prime field loses
that meaning unless the port meets **Cond(p)** (`FINITE_FIELDS.md` Section 4, Theorem 6): every
cell range-checked into a bound below p (C1), trace length below p (C2), and no atom able to wrap
modulo p (C3); LogUp also needs fewer than p looked-up entries. The port layer's planner computes
this for each (statement, field) pair [E, port-layer plans, working files]:
- C3 is checked per atom (each non-product factor of a constraint), which is exact because F_p has
  no zero divisors. A P13 root such as `s * (x - y)` needs only `|x - y| < p`; the B shape's single
  root is one atom of 52 to 250 bits on most statements, so B ports to 254-bit fields, to Goldilocks
  only for `regs_mod`, `hopped_64` (both narrowed) and `sudoku_9x9`, and to the 31-bit fields only
  for `sudoku_9x9` [E].
- zkFOL 0.7.0 spells a 32-bit natural as four 8-bit limbs, which in a 31-bit field can hold a
  value of p or more. Two traps follow. The forged remainder (r + 7,919, q - 1) needs a slack cell
  that is negative over Z and wraps in F_p; Rule W's 13-bit range check on the slack column (C1)
  refuses it, and so does the narrowed top limb of the slack's own spelling. The congruent spelling
  (limbs spelling x + p while x's own cell stays honest) wraps only the limb-recomposition atom
  (C3); narrowing each natural's top limb to 1 bit refuses it, and no other bound does. Stwo, for
  example, refused the first at the LogUp sum and the second at the 1-bit top-limb check [E; S:
  Stwo prototype report Section 8, working files]. The negative controls drop both kinds of bound
  together, so which bound carries the forged remainder is argued, not isolated by a run [A].
- Rule W: columns that are neither Word-looked-up, public, Boolean nor tied to a bounded cell get a
  range check as wide as their largest honest cell. That is sound for every witness, because the
  verifier fixes the widths, but complete only for the dumped instance [A]. A deployed port needs
  widths from zkFOL's types (Section 5).

The bounds are load-bearing on real provers. Negative controls with the planner's added range
checks and narrowings removed: Plonky3 accepted 22 forged proofs (forged remainder on 5 statements
and congruent limbs on 6, on each of KoalaBear and BabyBear) and Stwo accepted 26 on Mersenne31 (10
and 16), exactly the reference judge's prediction for a port without bounds. With the bounds every
one was refused [E].
On Goldilocks the forged remainder is refused even without them, as stage 2 predicted [E].

### 3.2 How each port encodes zkFOL

| zkFOL rule | Zinc+ (today) | Plonky3 | Stwo | halo2 |
|---|---|---|---|---|
| roots vanish on every row but the last | integer identities modulo a 256-bit transcript prime | `when_transition`, or a periodic gate when padded | preprocessed `active` column | selector on rows [0, N-1) |
| shift by one | shift predicate | next row | mask offset +1 (the wrap is seen only on the inactive row) | `Rotation(1)` with a zero tail |
| long shift, zero past the end (3 to 193 rows) | shift predicate | committed copy, zero-tail constraint, LogUp tying (i + k, copy) to (j, source) | committed copy with a preprocessed in-range column | `Rotation(k)` with forced-zero tail rows |
| Word lookups and planner range checks | GKR LogUp | in-AIR range tables, LogUp | LogUp into preprocessed tables; wide checks as 8-bit limbs | tagged-table lookups (subset argument, no multiplicities) |
| booleanity | program roots (rows 0 to N-2); zkFOL main now also states a pointer's bounds a row back, so they hold on row N-1 (Section 3.6) | every row | every row | every row |
| Selected and Permuted multisets | lookups | LogUp buses with periodic claim ids | LogUp with kind tags and membership layers | power sums over copied cells (quadratic in selection size) |
| point ties | point-tie terms | constancy plus a periodic row indicator | constancy plus a preprocessed indicator | copy constraint plus constancy |
| composed reads | pointer query | tuple LogUp (address, result) against (i, value) | tuple LogUp | broadcast columns and an equality selection (quadratic in rows) |
| public columns | public | equal to periodic columns built from the statement | a preprocessed tree the verifier rebuilds | instance columns |
| statement binding | statement absorbed by the verifier | SHA-256 statement digest absorbed before the first commitment | statement digest seeds the channel | instance values; keys derived from the statement |

Sources: the three prototype reports (Section 3 of each) and the port layer's API description, all
working files [S, E]. Each adapter enforces the planner's bounds, plus booleanity on every row
(Section 3.6), and refuses pairs the planner calls not portable [E].

### 3.3 The mutation suite

Every suite ran once through each backend's own forge path: the prover's own checks off or bypassed,
so the verdict is the verifier's [E: suite runs, working files]. Cells give refused / applicable.

| backend, mode | cell + 1 | limb 256 | selector flip | shift desync | forged remainder | congruent mod p | wrong read | wrong multiset | total |
|---|---|---|---|---|---|---|---|---|---|
| Zinc+, pinned | 18/18 | 16/16 (at the prover) | 9/9 | n/a | 70/70 | 48/48 | 2/2 | 2/2 | 165/165 |
| Zinc+, forge bypass | 18/18 | 16/16 | 9/9 | n/a | 70/70 | 48/48 | 2/2 | 2/2 | 165/165 |
| Plonky3 (KB, BB, GL), ZK off | 31/31 | 25/25 | 23/23 | 27/27 | 19/19 | 12/12 | 4/4 | 6/6 | 147/147 |
| Plonky3 (KB, BB, GL), ZK on | 31/31 | 25/25 | 23/23 | 27/27 | 19/19 | 12/12 | 4/4 | 6/6 | 147/147 |
| Stwo (M31), off | 8/8 | 6/6 | 7/7 | 7/7 | 5/5 | 6/6 | 1/1 | 2/2 | 42/42 |
| Stwo (M31), blinding | 8/8 | 6/6 | 7/7 | 7/7 | 5/5 | 6/6 | 1/1 | 2/2 | 42/42 |
| halo2 (Pallas) | 18/18 | 16/16 | 9/9 | n/a | 10/10 | n/a | 2/2 | 2/2 | 57/57 |

Totals: 765 applicable cases, 765 refused, none accepted, no crash [E]. Each backend's applicable set
equals the reference judge's set for its fields (183, 151, 43 and 75 cases), less only the shift
claims where a backend reads shifts straight from the committed column, so that there is no separate
value to claim (Zinc+ 18, Plonky3 4, Stwo 1, halo2 18) [E]. Where refused: Zinc+ at its ideal check
(145), lookup (18, of which 16 at the pinned prover) and pointer query (2); Plonky3 at the
out-of-domain constraint check (112) and the LogUp terminal (35); Stwo at the out-of-domain check (28)
and the LogUp sum (14); halo2 reports one combined failure, and a MockProver diagnosis on each case
confirmed the intended gate [E].

Backend-specific checks [E]: Plonky3's isolated synthetic forgeries, each aimed at one encoding (108
expectations over three fields, zero knowledge off and on), all held. Stwo's own 22 forgeries were
refused in each mode, its control (a cell moved by p, which leaves the statement true) was accepted
as designed, and 400 of 400 byte-flipped proofs were refused without a panic. halo2's own 22
forgeries were refused, including a nonzero tail past the end with every root still holding (18 of
18), which shows that the tail gate alone carries zero-past-the-end.

What the suite does not show [A]: it tests zkFOL-level forgeries against each verifier, not the
underlying proof systems' cryptographic soundness, which rests on Section 3.4 and on the upstream
projects' own assurance (Section 3.5).

### 3.4 Security levels and what they rest on

| backend, setting | bits | rests on | ceiling at 8,192 rows | hash, challenge field |
|---|---|---|---|---|
| Zinc+ (`ad21f9e`) | 100, the column-opening term only: 100 openings at inverse rate 8 under the 1.5 Johnson bound; other terms not computed [S: zkFOL `native/zkfol_zinc_plus/src/config.rs:68-78` at `738a0a3`] | Zinc+'s own analysis (ePrint 2026/855); upstream says it has not been audited [S] | not computed | integer identities modulo a 256-bit transcript prime |
| Plonky3, default | 100.6 conjectured (random words), 59.4 proven (blowup 2, 87 queries, 16 grinding bits) [E] | `p3-security`, the random-words regime that ePrint 2025/2010 proposes in its Section 1.5, unproven | as below | Poseidon2 (cryptanalytic security); degree-4 extension (31-bit fields) or degree 2 (Goldilocks), about 124 to 128 bits |
| Plonky3, proven | 100.2 proven (203 queries) [E] | Johnson-bound list decoding with unique decoding as fallback, including the LogUp, DEEP-ALI and batching terms [S] | KoalaBear and BabyBear 102.6 without privacy, 101.8 with it; Goldilocks 107.0 and 106.4; about 1 bit lower per doubling of the trace or the blowup [E, env R] | as above |
| Stwo, `conj100` | 100 by Stwo's formula, 41.5 in unique decoding [S, A] | the formula pow + log_blowup x queries, which assumes soundness up to capacity; StarkWare rates its own 117-formula-bit production setting at about 96 bits against known attacks [S] | not computed | Blake2s; QM31, about 2^124 |
| Stwo, `proven100` | 100.4 query bits in unique decoding (blowup 8, 121 queries) [A] | standard FRI analysis carried to the circle; the other error terms argued near 2^-104, no calculator run [A] | not computed | as above |
| halo2 | about 126.8 (Pollard rho on Pallas) [A] | discrete log in the Pallas group (conjectured; not post-quantum); knowledge soundness argued in the halo2 book in the algebraic group and random oracle models [S]; Schwartz-Zippel terms below 2^-237 [A] | not applicable | Blake2b transcript |

The ceiling [E, env R: the adapter's `p3-security` report forced to 600 queries; ceiling and
bit-probe logs, working files]. Past some query count the proven level stops
rising, because terms other than the query term cap it. On KoalaBear and BabyBear without privacy
the cap is 105.3, 104.3, 103.3 and 102.6 bits at 1,024, 2,048, 4,096 and 8,192 rows; with privacy
103.6, 102.6 and 101.8 bits at 2,048 to 8,192 rows; on Goldilocks 107.0 and 106.4 bits at 8,192
rows. A larger blowup lowers it in the same way (KoalaBear with privacy: 101.8, 100.8 and 99.8 bits
at blowup 2, 4 and 8). Extrapolating at 0.8 to 1 bit per doubling [A], 100 proven bits stop being
reachable on the 31-bit fields at about 2^15 to 2^16 rows with privacy and 2^16 to 2^17 without,
inside the 2^10 to 2^16 rows zkFOL targets [S: survey Section 1]; Goldilocks keeps 100 bits to
about 2^19 rows with privacy. The KoalaBear lane therefore holds only for traces below about 2^15
rows with privacy (2^16 without). Neither Plonky3 field, as configured, can reach the 128 provable
bits the Ethereum Foundation set as its end-of-2026 target [S: survey Section 2]; halo2's about 127
bits rest on discrete log instead. The way past the ceiling is a larger challenge field: Plonky3 at
`0d80373` defines a quintic extension of KoalaBear and cubic and quintic extensions of Goldilocks [S:
`monty-31/src/extension.rs:164`, `goldilocks/src/extension.rs:71, 131`], and soundcalc lists Pico at
128 bits on KoalaBear^5 and ZisK on Goldilocks^3 [S: survey Section 2]; the adapter was not tried
with them. The adapter must also fail closed when `p3-security` cannot meet the target: at blowup 8
with privacy, KoalaBear's cap is 99.77 bits, yet the adapter proved anyway, with 1,000 queries and
2.3 MB proofs that verified [E, env R: review logs, working files].

Since the study, the Plonky3 prover in this repository refuses a statement that cannot reach the
security asked for, which is 100 proven bits at the least. It also does 10 bits of proof of work
before the batched openings, where the study's adapter did none, and that raises the ceiling: on the
benchmark's recursion it proves KoalaBear traces of up to 262,144 rows at 100 proven bits, and fewer
in private ([README](../README.org)).

Recommendation [A]: deploy only proven settings on the STARKs. With zero knowledge on they cost
Plonky3 0.93x to 1.16x prover time where they ran; without it the ratios scatter from 0.6x to 1.7x
with grinding draws, and an earlier loaded run measured 1.05x to 2.0x [E, env L]. They cost
Plonky3 1.9x to 2.5x proof size on P13 and up to 3.0x on B, and cost Stwo 1.2x to 2.1x prover time
and 1.5x to 2.4x proof size [E, env Q]. On KoalaBear and BabyBear with zero knowledge they did not
run on the 8- and 16-row statements (Section 7.1). halo2's level is computational and comparable to
Pallas-based deployments such as Zcash Orchard [A].

### 3.5 Maintenance and audits

[E: git histories over 2026-09-21 to 2026-12-20, OSV and crates.io queries; S: READMEs, audit
reports, advisories; all from the survey, Sections 3 and 4, working files.]

| backend | 90-day activity | latest release | audits | advisories and disclosed soundness bugs |
|---|---|---|---|---|
| Plonky3 | 252 commits by 20 authors; none since 26 Oct 2026; downstream forks or pins by SP1, OpenVM, Miden, Pico | 0.8.0 (23 Sep), 0.9.0-rc.2 (16 Oct) | Least Authority, final report July 2024, the only audit in Plonky3's repository (predates `batch-stark`, `lookup`, the hiding PCS and `p3-security`); downstream audits not checked for Plonky3 coverage | CVE-2026-46654 (May 2026, high, challenger), fixed; 24 of the 80 commits touching `batch-stark`, `lookup`, `fri` and `uni-stark` since September are fix commits, including the soundness fixes #2574, #2579 and #2580 merged 24 to 26 Oct [E: git log at `0d80373`] |
| Stwo (`starkware-libs/proving`) | 372 commits by 15 authors in the proving monorepo (core, Cairo and circuits); head 20 Dec 2026 | crate `stwo` 2.3.0 (Jun 2026); SHARP tags Dec 2026 | zkSecurity audit of the Stwo-Cairo verifier (Jul 2025); core audit reports "will be linked as published" | a critical LogUp soundness flaw in stwo-cairo (June 2026), reported by Axiom and fixed |
| zcash halo2 | 79 commits by 8 authors; head 18 Dec 2026 | `halo2_proofs` 0.4.2 (26 Nov 2026) | zkSecurity, report 14 Jul 2026: verifier, transcript and commitment-verification paths; top finding medium, in the gadgets (an empty Sinsemilla hash); none in `halo2_proofs` | CVE-2026-54496 in `halo2_gadgets` (critical, fixed; the port uses no gadgets); multiopen fix in 0.3.1 (2025) |
| Zinc+ upstream | no commits; last on `main` 17 Aug 2026 | no tags | README: not audited, for research and education | outside the survey (Zinc+ is the baseline, not a candidate) |
| zkFOL's Zinc+ fork | 55 commits by 2 authors | | | |

### 3.6 Integration findings

- Ports enforce booleanity on every row, including the last row, which zkFOL 0.7.0's booleanity,
  stated as program roots, did not reach [A]. This is now fixed in zkFOL main: it states a pointer's
  bounds a row back as well, so they hold on the last row, which the program otherwise exempts (pull
  request #1, merge commit `42bcecf`, fix commit `1fe76b5`) [S]. No current statement was affected,
  since none reads that row's address bits or read result [E, S]. The `hopped_64` figures in this
  report are for its 0.7.0 statement. On zkFOL main its pointer bounds are also stated a row back,
  which adds terms and shifts at an unchanged degree [S: commit `1fe76b5`]; that version was not
  measured here.
- Plonky3's README warns that its verifier may panic on malformed proofs; the adapter runs it under
  `catch_unwind`, and a node verifier must do the same [S, E].

---

## 4. Privacy

### 4.1 What zero knowledge hides in a zkFOL proof

[A, on zkFOL's UAIR format as the study brief describes it, Section 2, working files]
- **Hidden (the witness):** every non-public column, which in zkFOL is the derivation: intermediate
  values of each recursion, the clause selector columns (which disjunct holds on each row), limb and
  range-check columns, composed-read address bits and results, lookup multiplicities, and solution
  cells such as the sudoku grid.
- **Public (the statement):** the program (so the relations and the formula), the declared shifts,
  lookups, multisets, ties and reads, the public columns and their values, the trace length, the
  column count, and the fact that the statement holds.
- **Leaks to close by design:**
  - The trace length reveals how long a derivation was (for a private Fibonacci index, the index):
    pad to fixed size classes. Plonky3's zero-knowledge mode pads small traces to 256 rows, which
    hides lengths only below that; halo2's domain, 2^(num_vars + 1), reveals the length as well;
    only padding to size classes hides it.
  - Widths fitted to the honest witness (Rule W) would put the bit length of each column's largest
    value into the verifier key. Under zero knowledge the widths must come from zkFOL's types.
  - Zinc+ today has no zero knowledge: its openings reveal evaluations and codeword entries of
    committed columns, so its proofs expose parts of the derivation in principle.
  - Hiding the formula itself needs a universal circuit (Section 4.4); no candidate's native mode
    does that.

### 4.2 What it costs

Table 7 [E, env Q]. Zero knowledge on divided by off, P13, default security, 4 threads.

| backend | prove, `regs_mod` (1,024 to 8,192 rows) | prove, small statements | verify | proof size | how |
|---|---|---|---|---|---|
| Plonky3 KoalaBear | 2.0x to 2.9x | 0.85x to 2.5x | 1.4x to 1.7x | 1.0x to 1.8x | hiding FRI; traces padded to the hiding budget (256 rows) |
| Plonky3 Goldilocks | 1.7x to 2.5x (3.3x at 8,192 rows with grinding removed) | 1.15x to 1.8x | 1.1x to 1.8x | 0.9x to 1.8x | as above |
| Stwo | 1.3x to 1.9x | 1.3x to 1.8x | 1.0x to 1.8x | 1.0x to 1.2x (3.5x on sudoku) | blinding rows (228 to 232 per trace) |
| halo2 | 0.95x to 1.04x | 1.09x (sudoku) | 0.87x to 1.18x | 1.0x | always on; the randomness is free, the reserved blinding rows double the domain of a full trace (1.35x to 1.5x [E, env L]) in every run |

In absolute terms at 8,192 rows with zero knowledge: Stwo 72.5 ms, Plonky3 KoalaBear 124 ms,
Plonky3 Goldilocks 220 ms, halo2 4,911 ms; Zinc+ has no such mode and takes 898 ms without it [E, env
Q].

### 4.3 How strong each claim is

- **halo2:** perfect special honest-verifier zero knowledge, claimed in the halo2 book
  (`book/src/design/protocol.md:411`), non-interactive in the random oracle model [S]. The port uses
  halo2's own hiding unchanged.
- **Plonky3:** a hiding FRI commitment (salted leaves, randomised trace extension, random codewords,
  a randomisation polynomial) with the budget N ≥ 2(queries + D x opening points) from ePrint
  2024/1037 [S: `fri/src/hiding_pcs.rs:71-90` at `0d80373`]. Plonky3 calls the batched construction
  "only statistically ZK" (`batch-stark/src/prover.rs:567`) and says a hiding commitment does not by
  itself make a composition zero knowledge (`docs/architecture.md:46`) [S]. A known leak through
  LogUp terminals when several AIRs share a bus (Plonky3 issue 2590) has its fix only on an unmerged
  branch; the port keeps every bus inside one AIR, so the honest terminal is zero [S, A]. Owed: a
  written simulator argument for this composition, and a calculation of the statistical distance at
  the chosen parameters [A].
- **Stwo:** no zero knowledge in the core [S, E: search of `crates/stwo` and the constraint
  framework]. The port's blinding mode adds random rows to the trace and is not proven zero
  knowledge [A]. A proven claim needs masking designed into the prover and a written proof: 2 to 4
  weeks inside `stwo`, plus checking that proof [A].
- **Not tested here:** no zero-knowledge property was tested empirically on any backend; the suites
  test soundness with zero knowledge on [E]. Useful tests: two witnesses of one statement give proofs
  of identical shape, and no witness cell appears in the proof or transcript in the clear [A].

### 4.4 Wrapping, and hiding the statement itself

- **Wrap a fast proof.** A non-private Stwo or Plonky3 proof can be wrapped in a zero-knowledge SNARK
  whose circuit verifies it, as SP1 does with gnark and OpenVM with Halo2; published figures put a
  wrap at 8 s on a GPU and Groth16 proving of a 2-million-constraint circuit at 15 to 50 s on CPUs
  (Section 2.10) [S]. At zkFOL's measured sizes, proving directly in halo2 (0.2 to 5 s) is cheaper
  than any published wrap, and a wrap needs a STARK-verifier circuit (Plonky3's recursion stack is
  unaudited and also paused) [A, S]. A wrap is worth building only for traces far beyond 8,192 rows,
  or for EVM verification.
- **Hide the formula.** Only a universal circuit hides the statement: a zkVM proving a zkFOL checker
  with the program as a private input committed by hash. Estimated 20 to 65 million RISC-V cycles for
  `regs_mod_8000`, about 13 s to 3.6 minutes at published zkVM throughput plus a wrap [A, survey
  Section 6], against Zinc+'s 0.9 s [E, env Q]. Use it only if the formula must be secret.

### 4.5 Recommended privacy design

1. Treat the program, the public columns and the size class as public, and say so in the API [A].
2. Use Plonky3's hiding path for private derivations, padded to fixed size classes whose minimum is
   sized from the final query count and extension degree (the study's adapter did not do this at
   proven security on the 31-bit fields; Section 7) [E, A].
3. Fix every cell bound from zkFOL's types, never from the witness [A].
4. Write the zero-knowledge argument for the one-AIR composition, and add the shape tests of
   Section 4.3 to CI [A].
5. Use halo2 where the strongest claim or inline size matters, and a zkVM only for a secret formula
   [A].

Since the study, the provers in this repository have taken up most of this. The README says that the
statement of a private proof is public, the length of its trace included (item 1). Plonky3 sizes the
padding from the final query count and the extension degree, on both of its fields (item 2). The
bounds of a private proof come from the program and the field alone (item 3). With such bounds a
private proof over Goldilocks no longer takes `power_2p32`, and one with halo2 does. halo2 proves in
private when asked (item 5). Fixed size classes are still open, and so are the written argument and
the shape tests of item 4.

---

## 5. Migration: what zkFOL would need to change

### 5.1 Changes, with effort

When this study was made, zkFOL main met item 3 for pointer bounds (Section 3.6), and none of the
other changes had been made. Since the study, zkFOL Plus has made most of them for its field
provers:

- **Made:** items 2, 3 and 7, and the compiler's part of item 1, in `Zkfol.Uair.Split` and
  `native/zkfol_field`. The statement of a field proof names the prover, the field, the security and
  a bound for every column, and then carries the version 2 bytes unchanged. Item 8 is made for
  Plonky3, Stwo and halo2: each has a crate of its own and pins its own Rust release, beside
  `native/zkfol_zinc_plus`.
- **Made another way:** item 4. A natural reaches a field prover as one column with one bound, and
  the prover cuts it into limbs.
- **Made in part:** item 10, whose tests run in each prover's crate and whose external review is
  still to be done, and item 11, as Section 4.5 says.
- **Not made:** items 5, 6, 9 and 12, and the node's part of item 1. The 31-bit fields refuse the
  wider values, statements with big integers prove on Zinc+ alone, the Modulus node verifies Zinc+
  proofs only, and halo2 takes a rule that reads a list on up to 256 rows.

Zinc+ still takes a single constraint, the older shape. The effort figures here and in Section 5.3
are the study's own, argued [A] from the three prototype reports (Section 9 of each, working files),
and assume engineers who know zkFOL.

| # | change | why | applies to | effort |
|---|---|---|---|---|
| 1 | Emit the P13 shape (one root per top-level conjunct, clause selectors) and let the node's verifier accept multi-root programs | B's single root wraps in small fields (it ports to the 31-bit fields only for sudoku, to Goldilocks for six of the nine statements), and B costs 1.2x to 2.4x more on the register recurrences on every backend (4.4x with zero knowledge on Plonky3) [E] | every port, and Zinc+ too | up to 1 week: the stage-2 patch exists; the node's verifier needs the multi-root interpreter and examples that assert exact shapes need updating [S: `FINITE_FIELDS.md` Appendix E; A] |
| 2 | Put each column's bound in the statement (Word width, booleanity, range width), derived from zkFOL's types and guards | C1 and C3: without the added range checks and narrowings, 22 (Plonky3) and 26 (Stwo) forgeries verify; witness-fitted widths make the key instance-specific and leak magnitudes under zero knowledge | every field (wider fields need fewer checks) | 1 to 2 weeks |
| 3 | Booleanity on every row, including the last | program roots skip the last row, which shifts can read; zkFOL main now states a pointer's bounds a row back as well, so they hold there (Section 3.6) | every port | within item 2 |
| 4 | 31-bit-safe naturals (30-bit, or two limbs) instead of four 8-bit limbs with a narrowed top limb | narrowing to 1 bit constrains what a natural may hold in a 31-bit field; the `regs_mod` top limb tolerates up to 6 bits [A] | KoalaBear, BabyBear, Mersenne31 | 1 to 2 weeks, within the emitter work |
| 5 | Multi-limb arithmetic for 33- to 62-bit values | `power_2p32` and `fib_regs_89` exceed 31-bit fields | 31-bit fields only; Goldilocks and Pallas need none today | 2 to 4 weeks (Plonky3 estimate), 3 to 6 (Stwo) |
| 6 | Big-integer statements (6,942-bit cells) | exceed every field here | every candidate | not costed; about 450 limbs per cell in a 31-bit field |
| 7 | Statement format version 3: backend, field, security preset, cell bounds, height, public values; one canonical digest absorbed before the first commitment | the verifier key must fix everything the proof depends on; today's format (`Zkfol.Uair.Wire`, version 2) has no field or bounds | every port | counted within item 2's 1 to 2 weeks |
| 8 | Backend crate and Rustler NIF replacing `native/zkfol_zinc_plus` | Plonky3 at `0d80373` does not build on the NIF's pinned rustc 1.91.0 [E, env R] | per backend | Plonky3 2 to 3 weeks, including raising the toolchain of the NIF and of the node verifier from 1.91.0 to a newer stable release (1.97.0 tested) and checking that the Zinc+ verifier kept for version-2 boxes builds on it (not yet checked); Stwo 1 to 2 weeks (prover on nightly); halo2 2 to 3 weeks |
| 9 | Node verifier (Section 5.2) | | per backend | 1 to 2 weeks |
| 10 | Assurance: the mutation suite, backend forgeries and byte-flip tests in CI; differential tests against the reference checker; external review | | per backend | 2 to 4 weeks, plus the review (an audit of halo2's circuit layer: 4 to 6 weeks of calendar time) |
| 11 | Zero-knowledge hardening (Section 4.5) | | Plonky3 | 1 to 2 weeks, plus checking the written argument |
| 12 | Scalable composed reads and multisets | zcash halo2 lacks dynamic lookups and challenges, so both grow quadratically | halo2, if spends outgrow 8 to 64 rows | 3 to 5 weeks |

### 5.2 The verifier in the node

- **Boundary.** The Modulus node (on the JVM) calls one C entry point, `zkfol_verify(statement,
  proof)`, which answers 1 or 0 and treats a decoding panic as a refusal [S: zkFOL
  `native/zkfol_zinc_plus/src/statement.rs:281-319` at `738a0a3`]. The study recommends keeping
  that boundary: one shared library that dispatches on the statement version to a verifier per
  backend [A]. All three candidates' verifiers build on stable Rust; only Stwo's prover needs
  nightly [S]. Plonky3 needs a newer stable release than the 1.91.0 the library pins today (Section
  5.1 item 8) [E, env R].
- **Speed.** Verification at 8,192 rows: Plonky3 2.2 to 7.3 ms, Stwo 4.0 to 8.1 ms, halo2 28.6 ms,
  Zinc+ 26.4 ms [E, env Q].
- **Robustness.** Run every verifier under `catch_unwind` (Plonky3's README warns of panics on
  malformed proofs) [S]; Stwo refused 400 of 400 byte-flipped proofs without a panic [E].
- **Keys.** Plonky3's port needs no verifying-key commitment (its periodic columns come from the
  statement). Stwo's verifier rebuilds a preprocessed tree per statement, which a node should cache.
  halo2 derives parameters per domain size and a verifying key per statement shape (49 ms to 2.6 s
  on four threads and up to 5.6 s on one, env Q), both cacheable [E, S].
- **Size policy.** Section 2.8: inline proofs fit only on halo2; a private Plonky3 proof at proven
  settings, 79% to 101% of 512 KiB at 1,024 to 8,192 rows, travels in the block's proofs section,
  which already sits outside the 512 KiB limit and holds three of the largest (Section 1 lists the
  routes). A node that
  verified these backends would need a size class and a limit per backend, priced on the inflated
  length as zkFOL's own analysis already requires [S: `PROOF_SIZE.md` 2b].
- **Boxes already locked.** Boxes committed to version-2 statement digests carry no field or cell
  bounds, so only a verifier with Zinc+'s integer semantics opens them as committed. How the node
  treats them is an open design decision for the project: keep the Zinc+ verifier for version-2
  statements until those boxes are spent, or re-lock them [A].

### 5.3 Effort by path

| path | scope | effort [A] |
|---|---|---|
| Plonky3 on Goldilocks (recommended) | items 1 to 3 and 7 to 11 (item 3 and item 7 counted within item 2) | 7 to 14 engineer-weeks plus an external review |
| add the KoalaBear lane, for traces below about 2^15 rows with privacy (Section 3.4) | items 4 and 5 | 3 to 6 weeks more |
| halo2 lane for private proofs on chain | items 1 to 3 and 7 to 10 for halo2, item 12 if spends grow | 2 to 3 engineer-months plus a circuit-layer audit |
| Stwo kept warm | its adapter in CI against the port layer | days |
| Stwo promoted | production P13 port; limbs and proven zero knowledge | 2 to 4 engineer-months, plus 1 to 2 engineer-months for limb arithmetic and proven zero knowledge |

### 5.4 Notes for the finite-field paper

- Theorem 6's conditions are load-bearing on real provers: drop the planner's added range checks and
  narrowings (C1 and C3) and two independent provers accept exactly the forgeries the reference judge
  predicts (22 on Plonky3, 26 on Stwo) [E].
- C3 can be checked per atom, which is exact over an integral domain; that is what makes P13 portable
  and B not [E, A].
- P13 `fib_regs_89` ports to Goldilocks (every atom stays below 2^63 with 62-bit range checks), which
  refines the expectation that it needs a field above 2^128 [E].
- A range-checked judgement needs bounds on every cell an atom reads, including cells of the last row
  reached through shifts, which zkFOL 0.7.0's in-program booleanity did not cover [A]. This is now
  fixed in zkFOL main, which states a pointer's bounds a row back as well, so they hold on the last
  row (Section 3.6).
- Theorem 6 fixes the width w per judgement; the planner fits widths per instance, which is sound for
  every witness and complete only for that instance. A compiler should derive w from types [A].
- LogUp's N < p never binds here (fewer than 140,000 entries) [E]; halo2's lookups count no
  multiplicities, so the condition does not arise there [S].
- On cyclic domains, zero past the end needs an explicit tail constraint; on halo2 the tail gate
  alone refuses a nonzero tail with every root still holding over Z (18 of 18) [E].

---

## 6. Candidates considered and set aside

[S, E from the survey, working files; A for the verdicts.] None of these was built or timed for this
study. Since the study, Binius64 has become one of the provers in this repository
(`native/zkfol_binius`). It puts multisets and computed reads in order with a permutation network, so
it needs no LogUp, and it has no private proofs here. Of all the provers here it is the fastest on a
contract-sized rule, and Plonky3 and Stwo are faster on the 8,192-row benchmark
([README](../README.org)). The table gives the study's own verdicts.

| candidate | strengths | why not now | revisit when |
|---|---|---|---|
| OpenVM STARK backend (SWIRL with WHIR) | audited by zkSecurity (v2.0.0); 100 provable bits per soundcalc; production since July 2026; multi-trace LogUp | no zero knowledge; next-row window only (like Plonky3); BabyBear needs limbs; API oriented to OpenVM; 3 commits by 1 author in 90 days | an audited STARK matters more than privacy |
| Barretenberg UltraHonk (with Noir, ACIR) | zero knowledge by default, small proofs, universal setup, Solidity verifier, very active | C++ reached over IPC, which breaks the in-process model; Noir 1.0.0 says it is unaudited; rows unrolled into gates | EVM verification is wanted |
| halo2, Axiom fork (KZG on BN254) | `lookup_any` and challenges (scalable reads, multisets); EVM verifier | weaker maintenance and audit coverage than zcash halo2; universal trusted setup | the halo2 lane needs EVM or long reads |
| zkVM route (SP1, RISC Zero, OpenVM, Jolt) | any checker, integer semantics free, statement can be private | an estimated 14x to 240x Zinc+'s prove time on `regs_mod_8000` at published throughputs on larger machines, more on 4 vCPUs, plus a wrap of 8 to 50 s (Section 4.4) | the formula itself must be secret |
| BitZ (`worldfnd/bitz`, `p3-bitz`) | closest to Zinc+'s integer semantics; active (165 commits in 90 days) | research code, no zero knowledge, no audit | it ships audited, private releases |
| Binius64 | zero knowledge by composition since Nov 2026; bitwise work is free | no audit; integer addition and multiplication costly; LogUp unsound in characteristic 2 | statements become bitwise |
| ProveKit / WHIR | transparent, zero knowledge by default, Groth16 wrap | R1CS loses the AIR structure; audit status unclear; nightly toolchain | it matures |
| gnark | nine audits; zero knowledge | Go is a poor fit for an in-process NIF; Groth16 needs a setup per circuit | as a fixed wrapper only |
| arkworks Groth16, Marlin | | setup per circuit; README calls Groth16 an academic prototype; Marlin unmaintained since 2022 | no |
| Ligetron | universal private checker via WASM | stalled since Aug 2026; C++ with WebGPU; no audit found | no |
| Nova, HyperNova, Sonobe | folding with zero knowledge | step-local, no lookups; 193-row shifts become step state | no |
| Expander | | AGPL-3.0 (conflicts with linking into the BEAM); stalled | no |
| Plonky2, Winterfell, Binius v0, PSE halo2, Zinc | | deprecated, stalled or in maintenance mode | no |

No audited or production integer-native backend exists as of 20 December 2026: Zinc stopped at a
proof of concept in August 2025, no public code was found for Zaratan or Limber, and Rotor's
evaluation was withdrawn [E, S]. Moving to a field backend, with Cond(p), is therefore the route the
study recommends.

---

## 7. Risks and open questions

### 7.1 Risks

Since the study, the provers in this repository have settled three of these rows. The bounds of a
private proof come from the program, so its widths are no longer fitted to the witness. The
statement of a field proof carries its bounds, and the verifier works out for itself that they are
enough. Plonky3 closes the adapter gap: it proves the 8- and 16-row statements in private on
KoalaBear as well. The other rows still apply, with the higher security ceiling that Section 3.4
gives.

| risk | evidence | mitigation |
|---|---|---|
| Plonky3's upstream stays quiet | no commit since 26 Oct 2026 after 454 commits in Sep and Oct; a recursion branch paused its CI "while the design is reviewed"; no public explanation found [E, S] | pin `0d80373`; keep the port thin behind the port layer; keep Stwo's adapter in CI; watch the downstream forks (SP1, OpenVM, Miden); if there is no upstream commit and no 0.9.0 final by a set date (say 31 March 2027), move the default to Stwo and keep privacy on halo2 or budget Stwo masking (Section 1) |
| Plonky3's assurance is older than its code | the 2024 audit, the only one in Plonky3's repository, predates `batch-stark`, `lookup`, the hiding PCS and `p3-security`, which have no production record we found; 24 of the 80 commits touching `batch-stark`, `lookup`, `fri` and `uni-stark` since September are fix commits, including the soundness fixes #2574, #2579 and #2580 [S, E] | pin `0d80373`, which carries those fixes; an external review of exactly those crates before production |
| private proofs too large for the input field | Table 6: a private Goldilocks proof at proven settings is 79% to 101% of 512 KiB, so on chain it travels in the block's proofs section, three of the largest to a block; a blowup of 8 still leaves about 340 kB at about 3x the prover time [E, env Q, R]; STARK compression not measured [A] | settle carriage first, an open design decision for the project (Section 1): halo2 for every private proof on chain, private Plonky3 proofs in the existing proofs section, off chain or wrapped, or a measured deflate |
| security ceiling on the 31-bit fields | `p3-security` caps the proven level at 101.8 to 105.3 bits on KoalaBear and BabyBear at 1,024 to 8,192 rows, about 1 bit lower per doubling; at blowup 8 with privacy the adapter proved at 99.77 bits instead of refusing [E, env R] | KoalaBear only below about 2^15 rows with privacy; a larger extension field past that; make the adapter fail closed below its target |
| zero-knowledge claims weaker than they sound | Plonky3 statistical with composition owed; Stwo's blinding mode not proven; nothing tested empirically [S, E] | Section 4.5; prefer halo2 where the claim must be strong |
| witness-fitted widths | Rule W: complete only for the dumped instance, and leaks magnitudes under zero knowledge [A] | item 2 of Section 5.1 |
| 31-bit fields need narrowing, and bounds are mandatory | 22 and 26 forgeries verify without bounds [E] | Goldilocks by default; bounds in the statement; negative controls in CI |
| adapter gap at proven security with zero knowledge | Plonky3 on KoalaBear and BabyBear cannot pad 8- and 16-row statements enough (256 rows against a budget of 258); it fails closed (no proof) [E, env Q] | size the padding from the final query count and extension degree (512 rows here) |
| measurement limits | one shared host (steal 8%, process offsets up to 1.5x); at most 8,192 rows [E] | confirm on dedicated hardware before relying on any difference below 1.5x |
| Stwo specifics | nightly prover, no published core audit, conjectured defaults [S] | stable verifier in the node; `proven100`; track StarkWare's audit |
| halo2 specifics | quadratic reads and multisets; linear-time verifier; discrete-log assumption, not post-quantum [A] | confine it to contract-sized statements; revisit the Axiom fork if reads grow |
| existing locked boxes | version-2 digests carry no bounds [A] | a node policy, an open design decision for the project (Section 5.2) |

### 7.2 Open questions

Since the study, three of these have been answered for the provers in this repository. Plonky3
proves over both fields, Goldilocks unless told otherwise, and on KoalaBear it takes longer traces
than question 2 says (Section 3.4). The bounds of a private proof come from the program and the
field, in `native/zkfol_field/src/bounds.rs` (question 7). Stwo takes its parameters from a full
count by proven bounds, LogUp included, in `native/zkfol_stwo/src/security.rs` (question 9). The
[README](../README.org) has the proof sizes of one contract-sized rule and the longest trace that
each prover takes, a start on questions 6 and 8.

1. Where will private proofs live: inline in the input (65,535 bytes), in the block's proofs
   section, which already sits outside the 512 KiB limit and holds three of the largest private
   Goldilocks proofs, or off chain? This decides whether private Plonky3 can be the default on
   chain, and whether halo2 is needed.
2. Goldilocks only, or Goldilocks plus a KoalaBear lane for the roughly 2x speed, which holds only on
   traces below about 2^15 rows with privacy (2^16 without)? Or a larger extension field, to lift the
   ceiling of Section 3.4?
3. Is a written statistical zero-knowledge argument for Plonky3's one-AIR composition enough for the
   project, or is halo2's claim required wherever privacy matters?
4. Will Plonky3's main branch resume, will 0.9.0 ship as final, and is an audit of the newer crates
   planned?
5. Will StarkWare publish a core audit of `stwo` and add a zero-knowledge mode to its core?
6. How large are Modulus contract spends (8 rows, up to 90 columns) on each candidate, raw and
   deflated?
7. What widths can zkFOL's types and guards guarantee per column, so that bounds come from the
   statement family rather than one witness?
8. How do the candidates behave at 2^16 rows and beyond, on dedicated hardware?
9. Does a full parameter calculation for circle FRI with LogUp confirm Stwo's `proven100` at 100
   bits?
10. Would Plonky3 on Mersenne31 (circle PCS), or shared range-table AIRs after the terminal-masking
    fix, change the speed picture?

---

## Appendix A. Evidence index

**Environment tags.** All on one shared KVM guest (Firecracker): Intel Xeon Processor @ 2.30 GHz
(family 6, model 167), 4 vCPUs, AVX-512 (F, DQ, BW, VL, IFMA, VBMI, VBMI2), 15.7 GiB RAM, Ubuntu
24.04.5 LTS, Linux 6.18.44; every job under `nice -n 19`.
- **Q**: the benchmark's runs on 21 December 2026, main schedule 00:06:54 to 00:35:24 UTC, grinding
  diagnostic 00:37:00 to 00:37:43, extra rounds 00:45:09 to 00:53:54. 1-minute load 0.39 and 0.36 at
  the starts (about 3 to 4 during runs, the benchmark's own threads); foreign CPU 1.9% of one CPU on
  average (95th percentile 7.2%); steal 8.2% on average (peak 16%). `RAYON_NUM_THREADS=4`, or 1
  where marked.
- **L**: the prototypes' own runs on 20 December 2026, while other builds ran: port layer (Zinc+
  baseline, load 3.6 to 6.2), Plonky3 prototype (3.6 to 4.7 for its final tables), Stwo prototype
  (2 to 6.7), halo2 prototype (0.1 to 8.6, sub-tagged Z-quiet, Z-loaded, Z-q2 and Z-b2b in its
  report).
- **R**: the study's review checks on 21 December 2026, 01:39 to 01:49 UTC, under `nice -n 19`, with
  the benchmark's binaries (Plonky3 rustc 1.97.0; Zinc+ rustc 1.91.0, plus a `simd` build of the
  same commit). 1-minute load 0.00 at the start of the one-thread run, 1.3 to 2.1 during the `simd`
  check and 1.2 to 1.6 during the blowup sweep, mostly the checks' own threads.
  `RAYON_NUM_THREADS` 1 or 4 as marked; medians of 3 to 10 repetitions; logs in the working files.
- **P**: stage 2 (`FINITE_FIELDS.md` Appendix A).

| claim or figure | label | env | where |
|---|---|---|---|
| every timing table (Tables 1 to 7), memory, build-flag check, grinding diagnostic, CPU and kernel time per process | E | Q | working files: benchmark tables, results file, raw timing log, grinding diagnostics, per-process records |
| one-thread run of the recommended setting, blowup sweep, `simd` build of Zinc+, security ceiling, toolchain check | E | R | working files: review logs (one-thread run, blowup sweep, `simd` check, ceiling and bit probes, extra runs, rustc 1.91.0 check, host records) |
| Plonky3 fix-commit count (24 of 80 since 2026-09-01 in four crates) | E | not timing | `git log` of Plonky3 at `0d80373` |
| proof-size fit against 65,535 bytes, 512 KiB and the 2,048,576-byte proofs section (Table 6, Sections 1 and 2.8) | E (derived from Q sizes) | Q | working files: benchmark results, computed in this report |
| mutation suites, agreement with the reference judge, negative controls | E | not timing | working files: suite runs and the benchmark tables (last sections) |
| planner verdicts, Rule W, narrowing, per-atom C3 | E, A | not timing | working files: the port layer's plan summary, API description and report |
| reference checker, semantics confirmed on 18 dumps | E | not timing | working files: the port layer's tests and reference-suite run |
| Zinc+ baseline under load (earlier figures) | E | L | working files: the port layer's Zinc+ baseline run |
| Plonky3 encoding, statement digest, zero knowledge design | E, S | L | working files: Plonky3 prototype report and adapter source |
| Plonky3 sources | S | | Plonky3 at `0d80373`: `docs/architecture.md:35-46`, `fri/src/hiding_pcs.rs:71-90`, `batch-stark/src/prover.rs:561-577`, `uni-stark/src/security.rs:388-392`, `security/src/fri.rs:117-136`, `monty-31/src/extension.rs:164`, `goldilocks/src/extension.rs:71, 131`, `util/src/lib.rs:472`, `README.md:201`; the adapter's challenge fields in its configuration source (working files) |
| Stwo encoding, blinding mode, security presets, byte flips | E, S | L | working files: Stwo prototype report, adapter source and results |
| Stwo sources | S | | `starkware-libs/proving` at `27d1eff`: `crates/stwo/src/core/fri.rs:118-120`, `core/verifier.rs:57-62`, `rust-toolchain.toml` |
| halo2 encoding, blinding cost, setup times | E, S | L, Q | working files: halo2 prototype report, adapter source and runs |
| halo2 sources | S | | `halo2_proofs` 0.4.2: `book/src/design/protocol.md:107-530, 411`, `src/plonk/prover.rs` |
| maintenance, audits, advisories, licences, published figures | E, S | | working files: the survey and its fetched pages and data (fetched 2026-12-20) |
| Zinc+ security parameters, toolchain pin, `simd` feature | S | | zkFOL at `738a0a3`: `native/zkfol_zinc_plus/src/config.rs:68-78`; `native/zkfol_zinc_plus/rust-toolchain.toml`, `Cargo.toml:28-30` |
| input field and block limits, deflate ratios, inline limit of 512 rows, the node's inflate cap | S | | zkFOL at `738a0a3`: `native/zkfol_zinc_plus/src/measure.rs:3-6`, `analysis/PROOF_SIZE.md` 2b to 2d |
| proposition versions 1 to 3; the `BlockProofs` section, outside the 512 KiB limit and capped at 2,048,576 bytes; the inflate cap set by the cost model | S | | modulus-node at `3ab2494` (release record of v0.2.0-testnet.2), under `ergo-core/src/main/scala/org/ergoplatform/`: `modulus/BlockProofs.scala:20-27, 78-90`, `network/message/ModifiersSpec.scala:15`, `settings/ValidationRules.scala:239`, `nodeView/state/ErgoStateContext.scala:329`, `modulus/ProofCompression.scala:40-44`, `modulus/ModulusInterpreter.scala:163`; modulus-docs `overview/boxes-predicates-and-proofs.md` |
| node verifier boundary | S | | zkFOL at `738a0a3`: `native/zkfol_zinc_plus/src/statement.rs:281-319` |
| statement format version 2 | S | | zkFOL at `738a0a3`: `lib/zkfol/uair/wire.ex:1-60` |
| Cond(p), Theorem 6, P13 shape, stage-2 next steps | S | P | `FINITE_FIELDS.md` Sections 2.2, 3.4, 4, 7 |

**Disk use** [E, `du` at 02:11 UTC]: the working files hold 2.1 GB (port 635 MB, bench 467 MB,
Stwo 303 MB, Plonky3 300 MB, halo2 275 MB, survey 167 MB, dumps 2.6 MB, review 184 kB).

## Appendix B. Versions and commits

| component | version, commit | toolchain and flags |
|---|---|---|
| zkFOL | 0.7.0 at `738a0a3`; a second tree adds the stage-2 patch (working files) | |
| Zinc+ (baseline) | `Modulus-zkFOL/zinc-plus` at `ad21f9e522cdcc21e82e81963d636c27ccad5594`; crypto-primitives `9ce6d879`; crypto-bigint 0.7.0-rc.9; rayon 1.12.0; feature `parallel` | rustc 1.91.0 (f8297e351 2025-10-28); generic x86-64 as built, native rebuild for the build-flag check; a review build for the `simd` check, recorded by the review as `--features simd` with `-C target-cpu=native` (env R; target since deleted) |
| port layer | `zkfol_port` 0.1.0 (num-bigint 0.4.8, num-integer 0.1.47, num-traits 0.2.19, serde 1.0.230, serde_json 1.0.157), in the working files; ready 20 Dec 2026 23:25 UTC | rustc 1.91.0 and 1.97.0 |
| Plonky3 | main `0d803737b681774186cd283b1fd2d8e493655c82` (2026-10-26), workspace 0.8.0; p3-air, field, matrix, koala-bear, baby-bear, goldilocks, challenger, commit, dft, fri, merkle-tree, symmetric, uni-stark, batch-stark, lookup, security, sha256, maybe-rayon; rand 0.10.5, rayon 1.12.0, postcard 1.2.0, sha2 0.11.3 | rustc 1.97.0 (2d8144b78 2026-07-07), `-C target-cpu=native`; adapter 1,977 lines of Rust; `cargo +1.91.0 check` fails in `p3-util` (`util/src/lib.rs:472`, E0658, `maybe_uninit_slice`) [E, env R] |
| Stwo | `starkware-libs/proving` main `27d1eff8e5cb5bc122382062a49d119fbee8e148` (2026-12-20); `stwo` and `stwo-constraint-framework` 2.4.0 from that tree; rayon 1.12.0, blake2 0.10.6, bincode 1.3.3 | rustc 1.102.0-nightly (09a4ad6b6 2026-12-16), `-C target-cpu=native`, codegen-units 16; adapter about 2,400 lines |
| halo2 | zcash `halo2_proofs` 0.4.2 (`020bb1812b34888ea51f8f2fdd6d194d3c747dc9`), vendored with a 24-line prover-only forge patch (no verifier file changed); pasta_curves 0.6.4 (`9fc259b1`); ff 0.14.0; group 0.14.0; blake2b_simd 1.0.5; rayon 1.12.0 | rustc 1.97.0; generic x86-64 as built, native rebuild for the check; adapter 1,425 lines |
| survey references | OpenVM stark-backend `82a788b`; soundcalc `aa65454`; WHIR `c056579`; zcash halo2 `258d728` | |

## Appendix C. Glossary

- **ABBA, IQR, steal**: the forward-then-reversed run order; the interquartile range; CPU time taken
  by the hypervisor.
- **AIR, UAIR**: algebraic intermediate representation, a table of columns with polynomial
  constraints between rows; zkFOL's uniform AIR has 2^num_vars rows and constraints that hold on
  every row but the last.
- **Atom**: a non-product factor of a constraint, such as `x - y` in `s * (x - y)`.
- **B shape, P13 shape**: zkFOL 0.7.0's single Figure 2 constraint; stage 2's one constraint per
  top-level conjunct with clause selector columns.
- **Blowup, rate**: the ratio of the evaluation domain to the trace length, and its inverse.
- **Cell bound** (the planner's "box"): the interval a column's cells are proven to lie in.
- **Composed read**: zkFOL's pointer read, result(x) = value(address bits of x).
- **Cond(p)** (C1, C2, C3): stage 2's conditions under which a prime-field proof keeps zkFOL's
  integer meaning: bounded cells, length below p, no atom wrapping modulo p.
- **Conjectured and proven security**: bits computed under a conjecture, or under proven
  Johnson-bound or unique-decoding bounds with every error term counted. Plonky3's conjectured
  figures use the random-words conjecture of ePrint 2025/2010 Section 1.5 (unproven; the paper
  advises proven bounds for deployment); Stwo's `conj100` uses the capacity-style formula, whose
  up-to-capacity conjecture that paper showed false in general.
- **Ceiling**: the most proven bits a configuration reaches however many queries it adds, set by
  the error terms other than the query term.
- **FRI, DEEP-ALI, out-of-domain point**: the STARK commitment's low-degree test, its quotient step,
  and the random point at which constraints are checked.
- **Forgeries of the suite**: `cell_plus_one` (a constrained cell + 1), `limb_256` (a limb out of
  range, its neighbour compensating), `selector_flip` (another clause selected), `shift_desync` (a
  wrong shifted value), `forged_remainder` (r + 7,919, q - 1, slack wrapping in the field),
  `congruent_mod_p` (limbs spelling x + p), `wrong_read`, `wrong_multiset`.
- **Goldilocks, KoalaBear, BabyBear, Mersenne31, Pallas**: prime fields of 64, 31, 31, 31 and 254
  bits.
- **Grinding**: a proof-of-work step that buys security bits for fewer queries.
- **Hiding commitment, statistical and perfect zero knowledge**: a commitment that reveals nothing
  about the committed data; a proof whose transcript is statistically close to, or identical to, one
  simulated without the witness.
- **IPA**: inner product argument, halo2's polynomial commitment over Pasta, with no trusted setup.
- **LogUp**: a lookup and multiset argument by sums of fractions; exact while the number of entries
  is below p.
- **Narrowing**: range-checking the top limb of a natural more tightly so its spelling stays below p.
- **NIF, Rustler; C entry point**: how zkFOL calls Rust from Elixir; how the node calls the verifier.
- **Periodic, preprocessed columns**: fixed columns the verifier knows, evaluated or committed.
- **Port layer, planner, reference checker, Rule W**: the study's shared crate `zkfol_port`, among
  the working files; its per-field port plan; its exact integer checker; its rule fitting range
  widths to the largest honest cell. Since the study, `native/zkfol_field` does this work in the
  repository.
- **Proof field, block cap, proofs section**: the 65,535-byte spending proof field of an Ergo
  input; the 512 KiB limit on a block's transactions; the block section that carries proposition
  version 2's proofs, outside that limit and capped at 2,048,576 bytes.
- **Zero past the end**: zkFOL's rule that a shifted read beyond the last row returns 0.
