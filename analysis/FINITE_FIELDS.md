# What zkFOL's logic needs from a field

*From first-order logic to finite fields and binary fields: a path for zkFOL*

Research report, 20 December 2026

This report asks what mathematics carries zkFOL's first-order logic from the integers, where its
semantics lives, to finite fields and binary fields, and what that means for proving speed. zkFOL
today proves on Zinc+; the constraint-shape changes measured here are a prototype against zkFOL
0.7.0, and the recommendations of Section 7 have not been adopted.

**Conventions.** [E] executed in this research, [S] read in a source, [A] argued here. Appendix A
maps each claim to its evidence and defines the environment tags (P, L, Z, M-bench, M-zkfol)
carried by measured figures; paper figures are the papers' own. "Integer SNARKs" is Gabbay and
Mendelsohn's draft of 29 September 2026, "2024/954" is ePrint 2024/954, "the fol-zinc draft" the
June 2026 conference draft; zkFOL is version 0.7.0 (738a0a3) and Zinc+ the commit it pins (ad21f9e).
Notation: [φ] is the value of the integer semantics of Integer SNARKs Figure 3 (2024/954 writes the
same brackets for its univariate semantics), ⟨φ⟩ the enriched polynomial of Integer SNARKs Figure 2,
whose value at a row is [φ], and V(φ) the value of any other encoding; "Figure 2 verbatim" means ⟨φ⟩
used unchanged as the constraint. Appendix D explains the Zinc+ and zkFOL terms.

## Abstract

The question was what mathematics takes zkFOL's first-order logic from the integers to finite fields
and binary fields, the way the zkFOL papers took it from logic to polynomials, so that zkFOL can
reach the speed of Zinc+. The route to Zinc+ needs no new semantics: Zinc+ checks every constraint
as an integer identity modulo a large prime drawn after the commitments (the fingerprinting move of
LFKN and Shamir), and Integer SNARKs Figure 2 transfers to it under one hypothesis that should be
stated, the integrality of the cells the formula reads. Zinc+'s binary-polynomial columns are read
as integers by evaluation at X = 2, which is exactly the mkQ map of Integer SNARKs. Zinc+'s speed
comes from the density and shape of its arithmetisation and its protocol choices rather than from
cheap bits [A]. Changing the shape of what zkFOL emits (one constraint per top-level conjunct,
clause selectors for disjunctions), with a small change to zkFOL's native bridge so that it passes
Zinc+ several constraints, halved prove time on the longest trace measured, with the same traces
accepted and refused [E, env P]. For fixed prime fields and binary fields we give compilations of
Integer SNARKs' Figure 1 syntax with soundness and completeness theorems, side conditions and costs.
Among the logical connectives only conjunction must be redesigned, using one of five resources
(constraints, randomness, witness columns, degree or field size); terms need no-wraparound
conditions or limbs, range checks become bit decompositions or lookups, and in characteristic 2
integer arithmetic moves into carry and multiplication gadgets. One principle covers every route:
conjunction packs values as coordinates in an extension without zero divisors, disjunction
multiplies there, and Figure 2's sum of squares is the norm of that packing for conjunctions of up
to 2, 4 or 8 atoms.

## 1. The answer in one page

1. **Zinc+ already checks the integer semantics.** [S, A] Zinc+ checks each constraint, written
   over Z[X], modulo a 128- to 256-bit prime drawn from the transcript after the commitments (zkFOL:
   256 bits, none pinned). A nonzero integer survives reduction modulo such a prime except with
   negligible probability (at most 2^−246.5 for a 510-bit value), so Figure 2's sums of squares are
   sound on Zinc+ for the cells that lookups or booleanity make integral. Elsewhere the commitment
   extracts rational cells: Figure 2 is exact over Q, so Zinc+ proves a Q-valued model whose
   looked-up and Boolean cells are natural, and whether that model yields an N-model is still to be
   checked statement by statement (Section 3.1; Section 8, question 1).
2. **The bridge to binary polynomials is evaluation at 2, which is mkQ.** [A, E] A binary_poly cell
   has 0/1 coefficients and b2int(s) = S(2) for S(X) = Σ_ν s_ν X^(ν−1), so ⟨φ⟩ with binary_poly
   cells lies in the ideal (X − 2) iff the integer semantics holds (Theorem 4, under four
   conditions).
3. **Where Zinc+'s speed comes from.** [S, E, A] Density and shape: one cell per 32-bit word, free
   rotations, 32-bit addition as one linear (X − 2) constraint, many low-degree constraints (the
   SHA-256 slice has 17, of degree at most 2), a faster ideal-check path for linear constraints (the
   MLE-first lane), an integer NTT encoder, folding and rate 1/8. This attribution comes from the
   code and from measurements of components; the showcase itself was not re-run. A binary_poly
   column costs 2.4x to 3.9x an i64 int column to prove, though 2.2x to 2.9x less than the 32
   one-bit int columns (without booleanity constraints) it would replace; the upper ends, 3.9x and
   2.9x, come from single-threaded runs [E, env M-bench]. Width matters more: a 7040-bit int column
   costs 1,578x an i64 column to commit [E, env M-zkfol].
4. **The shape changes and their effect.** [E, env P] zkFOL emits one constraint per statement, the
   whole Figure 2 polynomial, of degree 6 on the register recurrences and 12 on the doubling
   kernels. One constraint per top-level conjunct plus clause selectors for the member disjunctions
   lowers the degree to 2 (3 on the kernels) and brings prove time to 0.48x to 0.50x of today's at
   4,096 and 8,192 rows (at 8,192, 2,062.1 ms to 992.8 ms, or 1,026.0 ms with protocol booleanity
   as well) and 0.52x to 0.58x at 1,024 rows, with proofs 5% to 7% larger. 2,520 differential forgeries get the baseline's verdict and every forged trace sent to
   the prover is refused. The selectors do the work (the split alone gives 0.70x to 0.74x); gains
   shrink on 8- to 16-row traces, and at the 7040-bit cell tier the prototype's selectors cost more
   than they save. The prototype used one selector column per branch, more than Theorem 5 needs
   (Section 3.5), so its column costs are upper bounds and choosing the shape by tier is provisional
   [A].
5. **Fixed prime fields** (Plonky3 or Stwo style). [A, E] Theorem 6 gives an AIR over F_p for
   Integer SNARKs Figure 1, sound and complete under Cond(p): 2^w ≤ p, length below p, no wraparound
   in any atom, one inequality per range check. Disjunction stays a product, equality loses its
   square, conjunction is rebuilt (Section 2.3), and order becomes bit-decomposed differences or
   lookups. The power function needs p > (2^w − 1)²: 32-bit cells in Goldilocks, 15-bit cells in the
   31-bit fields.
6. **Binary fields** (Binius style). [A, E] In the binary tower, setting V(φ ∧ ψ) = V(φ) + X_h V(ψ)
   in the next field gives an exact, deterministic conjunction (2024/954 Remark 6.1.1's indeterminate
   made algebraic), and disjunction stays a product; the cost moves to integer arithmetic and to
   lookups (Theorem 8).
7. **The unifying principle.** [A, E] The semantics needs a positive semiring, and no finite field
   is one. Each route either keeps N and fingerprints (Zinc+), or keeps "disjunction = product in a
   domain" and replaces "conjunction = sum" by an exact conjunction. Conjunction packs the conjuncts
   as coordinates in an extension without zero divisors (Z[θ], F_{p^m}, the binary tower),
   disjunction multiplies there, and Figure 2's sum of squares is the norm of that packing in the
   Gaussian integers, quaternions or octonions. Conjunction can use any of five resources
   (constraints, randomness, witness columns, degree, field size); disjunction always costs degree or
   columns.

## 2. Why the integer semantics needs care in a field

### 2.1 Positivity

A commutative semiring is *positive* when it is zero-sum-free (a + b = 0 ⇒ a = b = 0) and has no
zero divisors; equivalently, its zero test is a homomorphism to the Booleans [S: Dannert, Grädel,
Naaf and Tannen]. The integer semantics of Integer SNARKs Figure 3 is a semiring semantics: [φ] is
the Grädel-Tannen N-semantics of nnf(¬φ) when an equation t = t′ is read as a relational atom with
provenance (t − t′)² (Grädel and Tannen themselves give equality atoms the values 0 and 1) [A; E on
3,000 random sentences]. So "[φ] = 0 iff φ holds" is the positivity of N, and by the Fundamental
Property (Grädel and Tannen, Proposition 5) reduction modulo q, a semiring homomorphism, commutes
with the semantics. What reduction loses is truth preservation: the only nonempty, additively
closed, zero-sum-free subset of F_p is {0}.

### 2.2 What survives and what fails

| construct (Integer SNARKs Figures 2, 3; 2024/954 Figure 2) | property used | in F_p | in characteristic 2 | minimal counterexample [E] |
|---|---|---|---|---|
| φ ∨ ψ and ∃ as products | no zero divisors | survives | survives | none (fails in Z/4: 2·2 = 0) |
| t = t′ as a difference | reduced ring | survives; the square only doubles degree | survives; (a − b)² = a² + b² | none |
| φ ∧ ψ and ∀ (over rows) as sums | zero-sum-free | fails | fails | F_2: 1 + 1 = 0 |
| two atoms as x² + y² | anisotropy | only for p ≡ 3 mod 4 | fails | F_5: 1² + 2² = 0 |
| three or more squares | anisotropy | fails for every odd p | fails | F_3: 1² + 1² + 1² = 0 |
| range checks by order | translation-invariant order | fails | fails | no such order on F_p or GF(4) |
| terms +, ×, constants | Z embeds in the values | wraps above p | collapses to parity | power function, 3-bit cells: 7·7 ≡ 2 (mod 47); 3·3 = 5 in GF(2^8) |
| natural(t) as four 8-bit limbs | p > 2^32 | vacuous for p ≤ 2^32 | the weights 2^(8k) vanish | zkFOL's own forged "13 mod 7919 = 7932" passes its polynomial and limb checks over BabyBear and Mersenne31 |

Figure 2 evaluated verbatim modulo p needs p above the largest sum at an AND node: for the power
function, p > (2^w − 1)^4 + 2^(2w) + (2^w − 1)², which is 2,514 at w = 3 [A]. Below it, false whole
tables are accepted up to p = 53 at w = 2 (3^0 = 2) and p = 2,417 at w = 3 (7^6 = 0) [E], above the 37
and 113 reported by an earlier pass that tested primes below 140 only.

### 2.3 Five resources for conjunction

**Theorem 1 (lower bounds).** [A; E on small cases] (a) If f ∈ F[v_1, ..., v_k], F a finite field,
vanishes exactly at v = 0 on all of F^k, then deg f ≥ k (Chevalley-Warning), and the norm form of
F_{q^k}/F_q attains k. (b) If f vanishes exactly where Π_i v_i = 0, then deg f ≥ k, also on every
box of values containing 0. (c) Part (a) needs atoms ranging over all of F^k. If every |v_j| ≤ B, as
for atoms over range-checked cells, one deterministic equation suffices once p is large:

$$\sum_{j=1}^{k}(2B+1)^{j-1}v_j=0 \text{ in } \mathbb F_p \iff v=0,\quad\text{exactly when}\quad p>\frac{(2B+1)^k-1}{2},$$

and the sum of squares Σ_j v_j² (degree 2 for every k) is exact for every p > kB². The bound of
(a) counts atom values: for atoms that are polynomials in n free cells the Chevalley-Warning count
is n, which can be smaller than k (five atoms over two cells admit a single equation of degree 2)
[E].

So an exact conjunction uses one of five resources. **Constraints**: one per conjunct.
**Randomness**: 2024/954 Remark 6.1.1(1)'s Z[φ] + Z′[φ′], exact as a polynomial identity with one
challenge per AND-nesting level used as powers,

$$V(\varphi_1\wedge\dots\wedge\varphi_k)=\textstyle\sum_{j=1}^{k}\Lambda_d^{\,j-1}V(\varphi_j),$$

with error D_Z/|K| over the challenge field K, D_Z being the total degree in the challenges
(Appendix C.9); one challenge shared across levels is unsound (Section 4.4). **Witness columns**: an
inverse witness turns a value into a falsity bit ({v·w = f, v(1 − f) = 0}), and clause selectors.
**Degree**: norm forms such as x² − n·y² with n a non-residue (Figure 2's two squares when p ≡ 3 mod
4). **Field size**: bounded atoms and p above the bound of (c); Zinc+'s random 256-bit prime
supplies this resource for Figure 2's conjunction, probabilistically. Disjunction has no such
escape: by (b), a k-way disjunction costs degree k or extra columns.

### 2.4 Packing and norms

**Proposition 2 (packing).** [A; E] Let R be an integral domain and A an R-algebra, free with basis
ω_1, ..., ω_m and without zero divisors (not necessarily commutative or associative); put
π(v) = Σ_j v_j ω_j. Then π(v) = 0 iff v = 0, and a product of elements of A (in any bracketing) is 0
iff a factor is. Hence ∨_{i≤k} ∧_{j≤m_i} (v_ij = 0), every m_i ≤ m, holds iff the m coordinates of
Π_i π(v_i) vanish, and each coordinate is k-linear in the atoms. If N : A → R is multiplicative and
vanishes only at 0, the single equation N(Π_i π(v_i)) = Π_i N(π(v_i)) = 0 is equivalent.

Instances (universal statements are argued [A] or standard [S]; execution [E] covered the ranges
given):
- **Z[i]** with N(x + iy) = x² + y² [E]. Figure 2's value of (e_1 ∧ e_2) ∨ (e_3 ∧ e_4) is a norm,

  $$(e_1^2+e_2^2)(e_3^2+e_4^2)=N\big((e_1+ie_2)(e_3+ie_4)\big),$$

  so the two degree-2 equations e_1e_3 − e_2e_4 = 0 and e_1e_4 + e_2e_3 = 0 replace one of degree 4,
  with no extra column.
- **Z[x]/(f)** for every monic f irreducible over Q, of any degree m (for example θ^m = 2), since
  Z[x]/(f) lies in a number field [A]; no zero divisor was found among small coordinates in any such
  ring tried, and every reducible f tried has one [E].
- **Quaternions and octonions** (m = 4, 8). Their norms are sums of 4 and 8 squares (Euler, Degen)
  [S], so Figure 2's value of a disjunction of conjunctions of at most 4 (or 8) atoms is the norm of
  the packed product [A; E on random disjunctions]. By Hurwitz's theorem [S] a composition formula
  (x_1² + ... + x_m²)(y_1² + ... + y_m²) = z_1² + ... + z_m², with each z_l bilinear, exists only for
  m = 1, 2, 4 and 8, so beyond 8 atoms Figure 2's value is the norm of no packing into an
  m-dimensional algebra [A] (the product with m² coordinates, which is CNF, always exists), while
  Z[θ] packs any width.
- **F_{p^m} over F_p**: f must be irreducible modulo p. x² − n with n a non-residue works for every
  odd p [A; E for p < 200]; Z[i] mod p fails for p ≡ 1 mod 4 ((1 + 2i)(1 + 3i) ≡ 0 mod 5) [E];
  x^4 + 1 factors modulo every prime [A; E for the primes below 1,000]; and quaternions and
  octonions have zero divisors over every F_p, since their norm forms are isotropic there [A; E for
  p ≤ 7]. The norm forms of Section 2.3 are the norms of these packings.
- **The binary tower** (Section 5) is a degree-2 packing at each level, and **Kronecker packing**
  (θ = 2B + 1) is Theorem 1(c), the same move as mkQ's evaluation at 2.

The challenge form is packing in the polynomial ring Z[λ] without reduction: reducing modulo an
irreducible f of degree m leaves m constraints, and a random λ leaves one, at error degree/|K|.

Costs for a disjunction of k clauses, each a conjunction of m atoms of degree δ [E on 39 exhaustive
families; A in general]:

| encoding | constraints | degree | extra columns | randomness |
|---|---|---|---|---|
| Integer SNARKs Figure 2 | 1 | 2kδ | 0 | none |
| CNF (∨ distributed over ∧) | m^k | kδ | 0 | none |
| packing in Z[θ] or F_{p^m} | m | kδ | 0 | none |
| challenge form | 1 | kδ | 0 | one challenge per AND-level |
| selectors (Theorem 5) | km | δ + 1 | k − 1 | none |
| selectors over ⌈k/g⌉ groups of g packed clauses | ⌈k/g⌉·m | gδ + 1 | ⌈k/g⌉ − 1 | none |

For the power function of Integer SNARKs Appendix D (clauses of 2 and 3 atoms): Figure 2, one
constraint of degree 6; packing in Z[2^(1/3)], three of degree 3 and no column; selectors, five of
degree 3 and one column (the SK example is in Appendix C.8).

## 3. Route A: Zinc+ as it is (recommended first)

### 3.1 Integer identities modulo a transcript prime

Zinc+ commits the witness columns, draws q, combines the rows with weights eq(r, ·) at a random
point r into one claim per constraint, tests each claim against its own ideal, and ties the claims
to the commitments in one sumcheck that folds the constraints with powers of a later challenge [S]
(Appendix D). Integer SNARKs Remark 34's random combination over rows is the eq(r, ·) weighting
(structured weights, error μ/q rather than 1/q, with μ = ⌈log2 l⌉ the number of row variables). The
fold batches claims already tested one by one, so it plays the part of 2024/954 Remark 6.1.1's Z, Z′
only for top-level conjuncts: UAIR constraints contain no challenge symbols.

**Proposition 3 (integer identities modulo a transcript prime).** [A; numbers E] Fix the extracted
witness. If at some row other than the last a constraint's value (its numerator, for rational
cells) is an integer R ≠ 0 with |R| < 2^h, then for q uniform among λ-bit primes

$$\Pr_q[\,q\mid R\,]\le\frac{\lfloor h/(\lambda-1)\rfloor}{P_\lambda},\qquad P_\lambda\approx\frac{2^{\lambda-1}}{\lambda\ln 2};$$

otherwise the ideal check accepts with probability at most μ/q, the later steps add terms of order
dμ/q, and the commitment adds its proximity error. For a 510-bit R the first term is 2^−118.5,
2^−182.9 and 2^−246.5 at λ = 128, 192 and 256.

*Integrality.* Zip+ extracts rational cells [S: Zinc+ `README.md:52`] of bounded height [S: the
Zinc+ repository note `docs/limber-2026-1635-sound-row.md:36`; the paper's extraction theorem was
not read]. Word lookups on int columns make cells integral [S: Zinc+ `README.md:52`], and so does
booleanity on binary or declared bit columns once q > 2H, for cells of height at most H [A, E:
Appendix C.3]; Integer SNARKs assumes integer witnesses (lines 431-434, 775-777). Figure 2 stays
exact over Q (squares are non-negative and Q has no zero divisors), so Proposition 3 gives a
Q-valued model whose looked-up and Boolean cells are natural. It gives an N-model, as in Integer
SNARKs Theorem 19, when every cell φ reads is so forced, or when every Q-model of the statement
yields an N-model.

*Degree and error.* The worst case over false traces grows with the constraint's magnitude, about
degree times cell width (power function, 32-bit cells, coefficient-sum bounds: 2^194 for Figure 2,
2^97 packed, 2^66 with selectors), so a lower degree also lowers this bound [E]. In 210,000 trials
(150 false tables for each of 35 statement-encoding pairs, each table tried against 20 fresh 31-bit
and 20 fresh 61-bit primes; values of at most 60 bits) no false table vanished [E]. *Never pin the
prime*: a pinned prime voids the sum-of-squares conjunction once atom values can reach about √p,
since three squares are isotropic modulo every odd prime (Section 2.2); Zinc+'s own code warns
against pinning [S].

### 3.2 binary_poly cells via (X − 2)

**Theorem 4 (mkQ is evaluation at 2).** [A; E] For a bit string s, b2int(s) = S(2) with
S(X) = Σ_ν s_ν X^(ν−1) (Integer SNARKs Definition 2), so mkQ^x_F(P) = ev_2(P̂) for every enriched
polynomial P, where P̂ replaces each cell and pointer read by the binary polynomial of its bits. As
Z[X]/(X − 2) ≅ Z, a judgement is valid iff at every row ⟨φ⟩ with binary_poly cells lies in (X − 2)
and the range checks hold (Corollary 28). Wider values v = Σ_k 2^(32k)·ψ_2(c_k) over 32-bit cells
give E′(c) ∈ (X − 2) iff E(v) = 0 over Z.

On Zinc+ this carries Theorems 19 and 27 and Corollary 28 over under four conditions [S, A]: (i)
cells of at most 32 bits, or 32-bit limbs; (ii) every cell column inside the protocol's booleanity
set (public binary columns are supplied by the verifier, so the protocol does not need to check
them); (iii) a read argument for pointer-read cells (Zinc+'s composed reads take int columns today);
(iv) the constraints B(B − 1) = 0 move into the protocol's degree-3 booleanity group. The 32
coefficients bound cells, not the X-degree of constraints (d cells reach 31d, which the ideal check
handles at linear cost); with 32-bit cells |⟨φ_pow⟩| stays below 2^193 [E] (the coefficient-sum
bound used in Section 3.1 gives 2^194). Bitwise facts (XOR, AND, rotations) are lifted to Z[X] with
overflow witnesses, since 2 is a unit after projection [S, E]; zkFOL's logic needs only the integer
reading.

### 3.3 What the compiler emits today

zkFOL [S] emits one constraint per statement, the Figure 2 polynomial, as a postfix program that the
NIF interprets into one assert_zero over int columns. Ranges are lookups: natural(t), meaning
0 ≤ t < 2^32, is four 8-bit limbs under Word(8), and guards and mod add natural slack, quotient and
remainder cells. A relation instance's predicate is in = 0 ∨ (in = 1 ∧ clause_1) ∨ ..., of degree
2 + Σ_i max(2, d_i). Pointer reads use Zinc+'s pointer query, with address-bit booleanity (b² − b)²
inside the polynomial. Cells are committed as integers at one of three tiers (i64, 768-bit,
7040-bit). The degree is not capped by a cell's 32 coefficients: a constraint of degree 64 proves and
verifies, and forged traces are refused at every degree [E].

After 0.7.0, zkFOL main [S: pull request #1, commit 1fe76b5] also states a pointer's bounds a row
back, address-bit booleanity included, so that they hold on the cube's last row, where the UAIR's
constraints are not required (Appendix D). None of the statements zkFOL emits today reads that
row's address bits or read result, so no current proof changes meaning [S: commit 1fe76b5];
pointer statements grow at an unchanged degree. Table 2's pointer statement was measured on 0.7.0,
before this change.

### 3.4 The shape changes, and why they are sound over Z

(a) **One constraint per top-level conjunct**, unsquared where nothing sums it: t = u becomes t − u,
a disjunction is the product of its branches, and a conjunction under a disjunction keeps Figure 2's
sum of squares; over Z this vanishes exactly where Figure 2 does [A]. The squares must stay under
every remaining sum: without them the power function accepts cells (2, 2, 0) with reads (0, 1, 1)
[E]. Splitting does not lower a disjunction's degree; zkFOL's maximum moved from 6 to 5 only because
the presence branch in = 0 loses its square [E].

(b) **Clause selectors.**

**Theorem 5 (selectors without Booleanity).** [A; E] Over any integral domain (Z, Q, F_p) the
system Σ_{i≤k} s_i = 1, s_i·v_ij = 0 (all i, j) is solvable iff ∨_i ∧_j (v_ij = 0). Booleanity is not
needed, k − 1 columns suffice (s_k = 1 − Σ_{i<k} s_i), nested disjunctions sum their selectors to the
enclosing one, and the degree is one more than the largest atom's. *Proof.* If no disjunct holds,
each has some v_ij ≠ 0, which forces s_i = 0 against Σ s_i = 1; if disjunct i holds, take s = e_i. ∎
Since Q is a domain, rational extraction is covered.

(c) **Pointer bits under protocol booleanity** instead of (b² − b)², which needs a statement format
that lists bit columns.

(d) **Packing in Z[θ]**, θ^m = 2 (Proposition 2): half Figure 2's degree, no column.

### 3.5 Measured results

The prototype changes only zkFOL's emitter and the NIF's interpreter (several roots, optional bit
columns), so the baseline and every variant run on one NIF build, interleaved. In baseline mode the
patched tree emits the same UAIR as 0.7.0 (same op count, columns and degree) and gives proofs of
the same size in bytes on four statements, and it passes all 234 tests, including their exact-shape
assertions [E]. Settings: **B** today's compiler; **S** (a); **S+sel** (a) and (b); **S+sel+bits**
(a), (b) and (c), with selectors also under protocol booleanity; **S+pack** (a) and (d).

**Table 1.** Fibonacci by registers modulo 7919 (guards and mod): median prove time of B, and ratios
to it; 7 interleaved rounds [E, env P]. Verify time stays within 8% of B for S, S+sel and
S+sel+bits (S+pack 0.88x to 0.96x); the interquartile ranges of B and S+sel+bits are disjoint at
every length.

| rows | B (ms) | S | S+sel | S+sel+bits | S+pack | proof bytes, S+sel+bits / B |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 279.7 | 0.73 | 0.55 | 0.58 | 0.97 | 1.058 |
| 4,096 | 1,033.5 | 0.72 | 0.50 | 0.50 | 0.95 | 1.069 |
| 8,192 | 2,062.1 | 0.71 | 0.48 | 0.50 | 0.93 | 1.057 |

**Table 2.** Six statements from the repository's examples: ratio of median prove time to B, range
over three runs of 21 interleaved rounds [E, env P].

| statement | rows (cube) | cell tier | max degree B / S / S+sel | S | S+sel | proof bytes S+sel / B |
|---|---:|---|---|---|---|---:|
| Fibonacci by registers, n = 89 | 128 | i64 | 6 / 5 / 2 | 0.81 to 0.88 | 0.77 to 0.85 | 1.059 |
| Fibonacci mod 7919 by doubling, n = 10,000 | 16 | i64 | 12 / 11 / 3 | 0.80 to 0.87 | 0.70 to 0.78 | 1.037 |
| Fibonacci by registers mod 7919, 1,000 steps | 1,024 | i64 | 6 / 5 / 2 | 0.70 to 0.74 | 0.52 to 0.57 | 1.051 |
| Sudoku 9 × 9 | 16 | i64 | 6 / 5 / 2 | 0.94 to 1.03 | 0.89 to 0.98 | 1.148 |
| pointer hops (6 composed reads) | 8 | i64 | 6 / 5 / 2 | 0.98 to 1.04 | 0.94 to 1.02 | 1.084 |
| exact Fibonacci by doubling, n = 10,000 | 16 | 7040-bit | 12 / 11 / 3 | 0.88 to 1.04 | 1.10 to 1.23 | 1.378 |

**Reading.** [A, fitted on E, env P] At a fixed length, prove time fits T ≈ a + b·(d + 2)·ops, with
d the largest constraint degree (d + 2 is the degree of Zinc+'s constraint sumcheck) and ops the
program length: fitted on B and S+sel+bits it predicts the other settings within 5.5% from 1,024 to
8,192 rows, and the constraint term is 57% to 68% of B's time. On the register recurrence selectors
cut (d + 2)·ops from 4,024 to 1,044, the split to 2,205, and packing only to 3,440, because the
program is a tree without shared subexpressions and expanding products multiplies its length (16x to
20x on the doubling kernels, where packing is 1.67x to 2.88x slower than B). The gain grows with
length because this term scales with the rows, while commitments, openings and lookups dominate at 8
to 16 rows. At the 7040-bit tier each 0/1 selector column is committed at full width, about 89 KB of
proof per column. The prototype gives every branch of a disjunction its own selector and keeps the
constraint Σ_j s_j = s_above, so a k-way disjunction costs k columns (3 on the register recurrences,
4 on the 7040-bit statement, 11 on Sudoku) [S, E]. Theorem 5 needs only k − 1, and in a member
disjunction the presence cell can serve as a selector: in·(in − 1) = 0 and in·e = 0 for each atom e
of the one live clause, or clause selectors summing to in when several clauses are live. The
measured column and proof-size overheads are therefore upper bounds, and the 7040-bit penalty may
shrink or vanish [A; neither leaner form was measured]. S+sel+bits and S+sel are within each other's
run-to-run spread, and S+sel's proofs are slightly smaller (Theorem 5: selector booleanity is not
needed). Soundness [E]: the repository's forgery examples and the forged cell traces sent to the
prover get the baseline's verdict, and so do 2,520 random cell forgeries with the adversary choosing
0/1 selector values; forged selectors sent to the prover (all zero, flipped, and a non-Boolean +1/−1
pair), which have no baseline counterpart, are refused, and non-Boolean selectors in general are
covered by Theorem 5. At the polynomial level Sudoku's constraint accepts 23 to 25 of its 30 cell
forgeries in the baseline and the prototype alike; its lookups are what refuse such forgeries, as
the two forged Sudoku traces sent to the prover show, while those 23 to 25 were checked at the
polynomial level only. The only test failures are exact-shape or wire-version assertions and the GT
face's display of selector rows (Appendix A).

**Table 3.** Degree and width on Zinc+ [E].

| measurement | result | env |
|---|---|---|
| one constraint of degree d, 1,024 rows × 4 columns: median prove ms at d = 1, 8, 16, 32, 64 | 31.5, 69.9, 152.6, 442.0, 1,684.2; proof bytes exactly 71,545 + 320(d − 1) | L |
| one synthetic statement, 1,024 rows × 4 columns, at the i64 / 768-bit / 7040-bit tiers | 71,545 / 179,257 / 1,038,777 bytes; prove 14.5 to 14.6 / 131.0 to 139.3 / 3,552.1 to 5,925.9 ms (two samples) | L |
| one column at 2^12 rows under zkFOL's code parameters | commit: 768-bit 50x and 7040-bit 1,578x an i64 column; 7040-bit opens 37x slower, proof 15.9x | M-zkfol |
| 8 naturals per row: binary_poly words under booleanity against zkFOL's 4 × 8-bit limbs under Word(8) | binary proofs 2.2x (2^11 rows) and 2.7x (2^13) larger; proving 1.7x to 2.0x slower in zkFOL's setting (checked encoder, combined lane), 1.1x to 2.0x over all variants | Z |

Zinc+'s showcase as reported by its paper (ePrint 2026/855, abstract; not reproduced here): 7 SHA-256
compressions followed by the multi-scalar multiplication part of an ECDSA verification, 40.6 ms
prove, 7.0 ms verify, 198 KB, on a MacBook Air M4 without zero-knowledge.

### 3.6 What not to do

- Do not pin a projecting prime for zkFOL statements (Section 3.1).
- Do not move natural numbers to binary_poly columns for their range checks alone; that measured
  slower and larger (Table 3). binary_poly words pay where a statement has bitwise structure (XOR,
  AND, rotations), which Integer SNARKs Figure 1 does not have.
- Do not drop squares inside a clause without selectors, CNF or packing (Section 3.4).
- Do not adopt packing on Zinc+ before the program can share subexpressions.

## 4. Route B: fixed prime fields (Plonky3 or Stwo style backends)

### 4.1 The compilation and its theorem

The F_p compilation A_p^enc(φ, R; w, l), for w-bit cells and length l [A]: cells are committed
columns range-checked to w bits; X is a preprocessed index column; a pointer read C_iC_j(X) is a
committed column r_ij with the tuple lookup (C_j(x), r_ij(x)) ∈ {(y, C_i(y)) : y ∈ [1, l]}, which
also discharges Integer SNARKs' pointer range checks (Definition 20(2)); atoms are t − t′;
disjunction is a product; conjunction is separate constraints at the top level and, under a
disjunction, the challenge form, selectors (φ in DNF), the is-zero bit form, or a norm or packing
form with f irreducible modulo p; reify keeps its Figure 3 value; a range check t < C_i becomes
C_i − t − 1, bit-decomposed or looked up.

**Cond(p).** (C1) 2^w ≤ p; (C2) l < p; (C3) for every atom t = t′ outside reify, p > max(L, U), where
[−L, U] is the interval of ⟨t⟩ − ⟨t′⟩ by interval arithmetic over the syntax tree (reify through its
Figure 3 bound); (C4) p ≥ 2^(w_R) + L_R for each range check whose difference lies in [−L_R, U_R],
w_R the bit length of U_R. Appendix C.1 gives the intervals and two conditions for other encodings.

**Theorem 6 (soundness and completeness over F_p).** [A; each lemma brute-forced on small
parameters; end to end on four judgements, w ≤ 4, primes below 140 (260)] Let (φ, R) be a
range-checked judgement in Integer SNARKs Figure 1 syntax and assume Cond(p).
1. (Completeness) For every interpretation ς with entries in [0, 2^w) and length l, if C ⊨_ς φ; R,
   then A_p^enc(φ, R; w, l) has a satisfying assignment with main columns ς(C) mod p (in the
   challenge form, for every value of the challenges).
2. (Soundness) Every satisfying assignment of A_p^enc(φ, R; w, l) (in the challenge form, with
   V(φ)(x; Λ) = 0 as a polynomial identity) has main columns ς′(C) mod p for a unique w-bounded ς′
   of length l with C ⊨_ς′ φ; R.

*Proof sketch.* By (C1) each main column lifts uniquely to [0, 2^w); by (C1) and (C2) the lookup
forces in-range pointers and honest reads; reduction commutes with terms; by (C3) an atom vanishes
modulo p iff it holds over Z; by (C4) the range checks hold over Z; the encoding is exact on atom
values (Theorem 5, Proposition 2, the challenge identity); Integer SNARKs Theorem 19 concludes. ∎ On
the power function, factorial, Fibonacci and a reify example, F_p satisfiability matched integer
validity at every tested prime above the bound, and a decider enumerating every auxiliary witness
agreed on 49,680 cases [E].

The theorem covers Figure 1 syntax. zkFOL's emitted UAIR adds index pins, limb spellings, slack rows
and plain-mode reads, each needing the same treatment (its 32-bit natural needs p > 2^33 once guards
are counted, its 64-bit mod comparisons p > 2^65), and the AIR range-checks every main cell, which
zkFOL does today only for natural cells. The protocol error is a sum of Schwartz-Zippel terms over a
challenge field of about 2^128 elements (Appendix C.9), and LogUp is exact iff N < p, with N the
number of looked-up entries in one LogUp identity, counted with multiplicity over its batched columns
(not the table size).

### 4.2 Fields

| field | p | p mod 4 (least non-residue) | power function, largest w: field-native | largest w: Figure 2 verbatim | widest limb for 2 / 4 / 8-limb products |
|---|---|---|---:|---:|---|
| Goldilocks | 2^64 − 2^32 + 1 | 1 (7) | 32 | 16 | 31 / 31 / 30 |
| BabyBear | 15·2^27 + 1 | 1 (11) | 15 | 7 | 14 / 14 / 13 |
| KoalaBear | 2^31 − 2^24 + 1 | 1 (3) | 15 | 7 | 14 / 14 / 13 |
| Mersenne31 | 2^31 − 1 | 3 (3) | 15 | 7 | 15 / 14 / 14 |
| secp256k1 base field | 2^256 − 2^32 − 977 | 3 (3) | 128 | 64 | 127 / 127 / 126 |

[E] For p ≡ 3 mod 4 the sum of two squares is anisotropic, so a two-atom Figure 2 conjunction
survives there; three squares never do. Below the bound, values become range-checked limbs with
carries, and a limb product is exact iff no column sum reaches p (two 2-bit limbs: unsound for every
prime up to 23, exact at 29).

### 4.3 The power function, compiled

Integer SNARKs Appendix D: φ_pow = (pow2 = 0 ∧ pow3 = 1) ∨ (pow1 = pow1(pow4) ∧
pow2 = pow2(pow4) + 1 ∧ pow3 = pow1·pow3(pow4)), with pow4 a pointer. Columns c1, ..., c4 and reads
r1, r2, r3 through (c4, r1, r2, r3) ∈ {(y, c1(y), c2(y), c3(y))}. Then [A; E]:
- selectors: s·c2 = 0, s(c3 − 1) = 0, (1 − s)(c1 − r1) = 0, (1 − s)(c2 − r2 − 1) = 0,
  (1 − s)(c3 − c1r3) = 0, which is five constraints of degree 3 and one column;
- challenge form: (c2 + λ(c3 − 1))·((c1 − r1) + λ(c2 − r2 − 1) + λ²(c3 − c1r3)) = 0, one constraint
  of degree 3;
- packing in F_{p^3} with a cubic irreducible modulo p: three constraints of degree 3;
- Integer SNARKs Figure 2: one constraint of degree 6.

Cond(p) is 2^w ≤ p, l < p and p > (2^w − 1)², and the lookup discharges the pointer's range check.

### 4.4 What fails below the bound

[E] The bound is tight wherever its extreme is attained: the largest primes accepting false power
tables are 7, 47, 223, 953 and 3,967 for w = 2 to 6, just below (2^w − 1)² (at w = 3, 7·7 ≡ 2 mod
47); none was found up to twice the bound [E], and none exists above it by the no-wraparound lemma
[A]. LogUp at N = p accepts p copies of a value outside the table; with l ≥ p the index column
aliases; one challenge shared across AND-levels accepts ((a ∧ b) ∨ c) ∧ d at (0, 1, 1, p − 1); and
zkFOL's forged remainder (Section 2.2) passes over BabyBear and Mersenne31 but not over Goldilocks.

## 5. Route C: binary fields (Binius style backends)

**Theorem 7 (tower conjunction).** [A; E] In the Wiedemann tower T_0 = F_2,
T_{i+1} = T_i[X_i]/(X_i² + X_{i−1}X_i + 1) with X_{−1} = 1, and with atom values in T_L, set

$$V(\varphi\wedge\psi)=V(\varphi)+X_h\,V(\psi)\in T_{h+1},\qquad V(\varphi\vee\psi)=V(\varphi)\cdot V(\psi),$$

where h is the larger level of the two operands, at which the product is also taken. Then
V(φ)(x) = 0 iff x ⊨ φ, with no witness and no randomness. *Proof.* {1, X_h} is a basis of T_{h+1}
over T_h, and each T_h is a field. ∎ The level rule matters: using the left operand's generator
accepts a ∧ (b ∧ c) at (1, X_0, 1) [E].

In the tower basis a + X_h·b concatenates bit strings, so conjunction is free and disjunction
multiplies in the larger field: a k-way disjunction of m-atom conjunctions is m equations of degree k
over T_L (CNF needs m^k), and the field doubles per conjunction nested under a disjunction. A finite
field has no transcendental element to serve as 2024/954 Remark 6.1.1's indeterminate, but the
tower supplies an algebraic one at every level; a random r ∈ GF(2^128) in its place gives the random
form, with error at most D_Z(φ)/|K| per row [E]. Negation is one inverse witness, ¬φ iff
∃w. 1 + V(φ)·w = 0, in place of the witness-free indicator 1 + a^(|K|−1) behind 2024/954 footnote 37
(the footnote says degree n; for a field of n elements the least degree is n − 1) [E].

**Integers are the cost** [S, E]. XOR, rotations and equality are linear; addition and subtraction
modulo 2^W take one committed carry or borrow word; multiplication is schoolbook (about W(W − 1)
carry bits) or Binius64's IntMul in the exponent of GF(2^128)*, which needs a parity condition;
ranges [0, 2^W) are free. Mod-2^W arithmetic is faithful only while every atom difference stays
below 2^W. LogUp is unsound in characteristic 2, where multiplicities count modulo 2; grand products
with integer exponents remain sound. Appendix C.10 has the gadgets and counterexamples.

**Theorem 8 (binary-field compilation BF_W).** [A; E] Let W satisfy (H_W): |⟨t⟩ − ⟨t′⟩| < 2^W for
every atom (inside reify too), every range-check term in [−2^(W−1), 2^(W−1)), and w < W. For
range-checked (φ, R) and cells in [0, 2^w), the judgement is valid iff BF_W(φ, R) is satisfiable with
the cell words fixed to the cells' binary expansions. Terms are W-bit words computed by mod-2^W
gadgets, atoms are pack(t ⊕ t′), conjunction is the tower (or selectors, or the random form),
disjunction the product, and range checks are signed comparators and borrow chains. The equivalence
is exact in the tower and selector forms; in the random form a false statement passes for at most a
(μ + D_Z(φ))/|K| fraction of the challenges. On the power function: 0 mismatches over 262,656
exhaustive and 60,000 random tables, and z3 with every auxiliary word free agrees on 440 of 440 [E].

**The trade.** Characteristic 2 makes the logic cheaper (no squares, free conjunction) and the
integer arithmetic dearer (each + costs W committed bits, each × O(W²) bits or a GKR
exponentiation). Binius64's own guidance prices XOR, NOT, rotations and constants as negligible,
AND, OR and select at one constraint, addition and comparison at one to two, and multiplication at
roughly 4 or 5 [S]. For zkFOL's integer recurrences this route costs more than Route A; it pays for
bitwise statements such as hashes (costs per construct in Appendix C.6).

## 6. Where this sits in the literature

LFKN and Shamir arithmetise over the integers, then reduce modulo a prime too large to wrap (LFKN
take p in (N!, 2N!)) or a random one ("a random prime will do", in Arora and Barak's presentation of
Shamir); Zinc+'s transcript prime is this move. Grädel and Tannen (arXiv:1712.01980, 2017) give the
semiring semantics and the Fundamental Property used in Section 2.1 (PODS 2007 is Green,
Karvounarakis and Tannen's "Provenance semirings"). Zaratan (ePrint 2024/1548, PKC 2026), Zinc
(2025/316, CRYPTO 2025), Zinc+ (2026/855) and Limber (2026/1635) prove integer relations over a prime
chosen after commitment; Limber does so over any field PCS, small fields included. BitZ (2026/2141)
commits the bits of integer coefficients over a binary field and proves the claims over a random
prime field, with range checks "essentially for free" (abstract): it is the published route closest
to integers at binary-field commitment cost, and it keeps zkFOL's semantics. Binius (2023/1784),
FRI-Binius (2024/504) and the Binius64 Blueprint are the toolkit of Section 5, and Papamanthou,
Tamassia and Triandopoulos (CRYPTO 2011) certify set intersection as a gcd by divisibility and a
Bezout identity. No other compositional arithmetisation of full first-order logic into finite-field
constraints was found; the nearest systems handle Datalog (Circuitree) or SQL (PoneglyphDB, ZKSQL)
[S, A; the searches were limited].

**2024/954 Remark 6.1.1(1), realised.** *gcd*: [φ ∧ φ′] = gcd([φ], [φ′]) is exact at every point of
every extension (Bezout); a certificate g, u, v, a, b with P = gu, Q = gv, aP + bQ = g holds exactly
for associates of the gcd (five committed polynomials, three identities at a random point, error at
most 3(deg P + deg Q)/|K|) [A, E], which is the Papamanthou-Tamassia-Triandopoulos technique.
*Random indeterminates Z, Z′*: exact with one challenge per AND-level (Section 2.3), algebraic as the
tower generator (Theorem 7) or as packing (Proposition 2), and supplied by Zinc+'s constraint fold
for top-level conjuncts. Footnote 37's complement becomes one inverse witness.

## 7. Recommended next steps

Ranked by expected gain against effort.

1. **Adopt the split with clause selectors and no booleanity at the i64 tier.** [E, env P] Gain:
   0.48x to 0.57x prove time on the 1,024- to 8,192-row recurrence and 0.70x to 0.85x on the 16- and
   128-row recurrences, with proofs 4% to 15% larger (with one selector column per branch, Section
   3.5). Effort: small; the prototype patch exists (Appendix A). No wire-format change is needed,
   but verifiers must run the multi-root interpreter, since 0.7.0 refuses a program that leaves
   more than one root [S]. Examples asserting exact shapes (degree 4, 107 ops, 6 and 11 columns)
   should assert relations, and the GT face must display selector rows ({:sel, n}).
2. **Choose the shape by cell tier, provisionally.** [E, A] Selectors at i64, the split alone at the
   768-bit and 7040-bit tiers, pending the k − 1 and presence-as-selector measurements: re-measure
   the 7040-bit tier, and the 768-bit tier (not yet run), with k − 1 selectors per k-way disjunction
   and with the presence cell as its own selector (Section 3.5) before fixing the policy.
   Committing 0/1 columns narrow would remove the wide-tier penalty but needs mixed-width int
   columns [A].
3. **Keep cells narrow.** [E] Width is the largest single lever (Table 3); prefer reduced forms where
   the meaning allows (the doubling rewrite's mod-m kernel keeps every cell below m).
4. **Let the program share subexpressions** (a dup or let operation, or a DAG), then re-measure
   packing and the selector-packing hybrid; a product of k branches of m atoms would then cost about
   k·m² multiplications [A].
5. **Settle a statement-version policy**, an open design decision for the project, before carrying
   protocol bit columns; the prototype's version 3 is a sketch. Re-measure pointer-bit booleanity on
   long composed-read traces [E, A].
6. **State the integrality hypothesis per statement**: find the statements whose Q-models are
   N-models, and range-check the remaining cells [A].
7. **In the papers**: Theorem 1 (five resources, asymmetry for disjunction); Proposition 2
   (packing as the meaning of conjunction, Figure 2 as a norm); Theorem 6 as the F_p counterpart of
   Corollary 28; Theorem 8. Theorem 6 is a composition of lemmas proved on paper and brute-forced on
   small parameters, so a Lean or Coq proof would remove the remaining [A] labels [A].
8. **Witness generation for long traces.** [E; the log was not kept] AL, zkFOL's witness generator,
   exceeded its 256M-word heap at 16,000 iterations of the register recurrence, which caps the trace
   lengths that can be benchmarked.
9. **Routes B and C when a specific backend is wanted.** [A] The theorems and parameters are ready
   for Integer SNARKs Figure 1 syntax; zkFOL's extra constructs and its 64-bit comparisons
   (p > 2^65) still need the same treatment. Among the common small fields only Goldilocks hosts
   zkFOL's 32-bit naturals with a field-native encoding.
10. **binary_poly words only with bitwise term formers** (XOR, AND, rotations on words), where
    Zinc+'s SHA-256 gadgets apply, subject to Section 3.6 and to measurement in zkFOL's own
    commitment configuration [E, A].

## 8. Open questions

1. Which zkFOL statements have only integral rational models, and how cheaply can integrality be
   forced for the rest?
2. Is there a closed form for the least prime admitting an exact degree-1 conjunction on a box (11,
   against 17, the least prime above the Kronecker bound 13, for B = 1 and k = 3)?
3. Encoding choice as optimisation (Integer SNARKs Remark 33), using prove time ≈ a + b(d + 2)·ops
   plus a per-tier column cost.
4. reify in field-native encodings: reifying bits instead of Figure 3 values changes its meaning and
   needs its own soundness statement.
5. The univariate route of 2024/954 over F_p beyond len ≤ p: on a multiplicative subgroup the pointer
   range check ptr^n = 1 has degree n (log2 n squaring columns bring it to degree 2).
6. Proposition 3 against the Zinc+ paper's own rational-extraction theorem, which could not be read
   here.
7. Not yet measured: composed reads on long traces, 2^16 rows and more, the 768-bit tier, and
   whether linear constraints in an (X − a) ideal (equal to "= 0" on int cells) would reach Zinc+'s
   MLE-first lane for linear constraints.
8. Theorems 6 and 8 on a judgement with reify and a range check with a negative constant.

---

## Appendix A. Evidence index

**Environments.** All timings ran on one shared KVM guest: Intel Xeon @ 2.30 GHz (family 6, model
167), 4 vCPUs, one thread per core, AVX-512, 15.7 GiB RAM, Ubuntu 24.04.5, Linux 6.18.44. Other jobs
ran at the same time, so absolute times are upper bounds and ratios within one run are the figures
to compare.

| tag | what | software and settings | load (1-minute average) |
|---|---|---|---|
| P | prototype on real zkFOL statements | zkFOL 738a0a3 + `stage2/prototype/prototype.patch`; NIF built by mix compile (rustler 0.38, cargo rustc --release, opt-level 3), rustc 1.91.0, default features (parallel, rayon, 4 threads), simd off; zkFOL's polynomial-commitment code: IPRS over F7340033, inverse rate 8, 100 openings, overflow checks on; Zinc+ ad21f9e, crypto-primitives 9ce6d87; Erlang/OTP 27.3.4.9, Elixir 1.18.4, MIX_ENV=test; 21 interleaved rounds per cell in three runs, 7 in the sweep | 2.41 to 4.00 (medians 2.90 to 3.68) |
| L | NIF crate tests (degree sweep, tiers) | copy of zkFOL's NIF crate, cargo test --release --offline; rustc 1.97.0; Zinc+ ad21f9e, crypto-primitives 9ce6d87; default features (parallel, rayon, 4 threads), no simd; zkFOL's polynomial-commitment code as in P; 1,024 rows × 4 columns; medians of 3 in the degree sweep, two single samples per tier | 4.5 to 6.2 |
| Z | Zinc+ range-check A/B | external crate on Zinc+ 9d28f3f (contains ad21f9e); rustc 1.97.0; -C target-cpu=native; release, LTO off, codegen-units 16; feature simd; one thread; IPRS over F65537 (not zkFOL's F7340033), inverse rate 8, row length 2048, 100 openings, unfolded; transcript-drawn 256-bit prime; 8 values per row, one constraint per value; checked and unchecked encoders, combined and MLE-first lanes (zkFOL's setting: checked, combined); medians of 5 over 2 or 3 runs | 2 to 6 |
| M-bench | column-family costs under Zinc+'s own bench code | external harness on Zinc+ 9d28f3f; rustc 1.97.0 (LLVM 22.1.6); features simd parallel unchecked; -C target-cpu=native; lto true, codegen-units 1; IPRS over F65537, inverse rate 4, 147 openings (commitment alone) or 150 (end to end), flat single-row matrices, overflow checks off; end to end: K witness columns of one family under one trivially true constraint, with the bench's fixed projecting prime; 4 threads, or 1 where marked; min and median of 3 to 5 | 2 to 9 |
| M-zkfol | the same harness under zkFOL's code parameters | build as in M-bench; zkFOL's polynomial-commitment code (IPRS over F7340033, inverse rate 8, 100 openings, overflow checks on, zkFOL's row length); commitment alone (commit, open and verify one column); 4 threads; min and median of 3 to 5 | 2 to 9 |

Non-timing checks used Python 3.11.18 (standard library; z3-solver 5.5.0 and sympy 1.14.0 where
noted), run at nice 19. Prototype setting names: B = `[]`, S = P1 `[:split]`, S+sel = P13
`[:split, :selectors]`, S+sel+bits = P123 `[:split, :bits, :selectors]`, S+pack = P1K
`[:split, :packed]`. Statement names: `fib_regs_89`, `fib_doubled_mod_10000`, `regs_mod_1000` (sweep:
`regs_mod_4000`, `regs_mod_8000`), `sudoku_9x9`, `hopped_64`, `fib_doubled_10000`.

Paths that follow "Zinc+" or "zkFOL" are in those repositories, with Zinc+ lines at ad21f9e and
zkFOL lines at 0.7.0 (738a0a3) unless marked. All other paths are relative to the study's working
files (scripts, logs and the prototype patch), available from the zkFOL maintainers on request.

| claim | label | evidence | env |
|---|---|---|---|
| Zinc+ draws q after the commitments; zkFOL pins none | S | Zinc+ `protocol/src/prover.rs:344-411`, `protocol/src/fixed_prime.rs:12-19`; zkFOL `native/zkfol_zinc_plus/src/config.rs:58-67` | |
| challenge order; per-constraint claims; fold | S | `stage2/referee/REPORT.md` ER3 (Zinc+ `piop/src/ideal_check.rs`, `piop/src/combined_poly_resolver.rs:339`, `protocol/src/verifier.rs:521-544`) | |
| prime-divisor bounds 2^−118.5 / 2^−182.9 / 2^−246.5; three squares vanish mod the secp256k1 prime | E | `zincplus-map/scripts/check_projecting_prime.py`, `zincplus-map/logs/check_projecting_prime.log`; `stage2/referee/logs/r5_numbers.log` | |
| rational cells, integral under Word lookups; the extractor's height bound; integer witnesses assumed | S | Zinc+ `README.md:52`, Zinc+ `docs/limber-2026-1635-sound-row.md:36`; Integer SNARKs lines 431-434, 775-777 | |
| booleanity forces integral cells once q > 2H (Appendix C.3) | A, E | `stage2/referee/logs/r5_numbers.log` | |
| 0 of 210,000 projection trials vanish (150 false tables × 35 statement-encoding pairs × 20 primes × 2 sizes); coefficient-sum bounds 2^194 / 2^97 / 2^66 | E | `stage2/lab/logs/p1_zinc_path.log` | |
| mkQ = evaluation at 2; (X − 2) membership iff validity | A, E | `theory-binary/scripts/check_4_evalat2.py`, `theory-binary/out/run_all.log`; `stage2/lab/logs/p0_reference.log` (444,849 tables, 10,500 rows) | |
| the four conditions for binary_poly cells | S, A | `stage2/referee/REPORT.md` ER6; Zinc+ `uair/src/lib.rs` (booleanity, composed reads) | |
| the Figure 3 integer semantics = Grädel-Tannen semantics of the negation | A, E | `literature/scripts/checks.py` check 10, `literature/checks-output.txt`; wording `stage2/referee/REPORT.md` ER17 | |
| counterexamples of Section 2.2 | E | `theory-prime/logs/s1_algebra.log`, `s3_quantifiers.log`; `theory-binary/out/check_1_algebra.txt`; `zkfol-lowering/scripts/field_checks.out`, `slacked_forgery.out`; `stage2/lab/logs/p2_prime.log` | |
| Figure 2 verbatim mod p: false tables up to 53 (w = 2) and 2,417 (w = 3) | E | `stage2/lab/logs/p2b_tables.log` | |
| Theorem 1(a); (b) on boxes; (c) bounded atoms | A, E | `theory-prime/logs/s1_algebra.log`; `stage2/referee/logs/r6_box_disjunction.log`; `stage2/referee/logs/r1_bounded_conjunction.log` | |
| one challenge per AND-level; sharing counterexample; D_Z allocation | A, E | `theory-prime/logs/s2b_refinements.log`; `stage2/referee/logs/r4_challenge_levels.log`; `stage2/lab/logs/p2_prime.log` | |
| Proposition 2 and its instances; norm identity for Z[i], H, O only | A, E | `stage2/referee/logs/r2_packing.log`; `stage2/lab/logs/p5_packing.log` | |
| cost table for k clauses of m atoms; SK example | E, A | `stage2/lab/logs/p5_packing.log`, `stage2/lab/REPORT.md` Section 7.2 | |
| Theorem 5 (selectors without Booleanity) | A, E | `theory-prime/logs/s2_conjunction.log`; `stage2/lab/logs/p1_zinc_path.log`, `p2c_exact_class_fp.log` | |
| squares must stay under sums (cells (2, 2, 0)) | E | `stage2/lab/logs/p4_adversarial.log` | |
| what zkFOL emits | S | zkFOL `lib/zkfol/ast.ex:169-204`, `lib/zkfol/uair.ex:58-60, 137-192, 281-308`, `lib/zkfol/phi.ex:139-174`, `lib/zkfol/uair/composed.ex:89-142`, `native/zkfol_zinc_plus/src/runtime.rs:147-150, 201-238`, `config.rs:131-137` | |
| 0.7.0 refuses a program with more than one root | S | zkFOL `native/zkfol_zinc_plus/src/runtime.rs:235-237` | |
| zkFOL main, after 0.7.0, also states a pointer's bounds a row back | S | zkFOL commit 1fe76b5 (`lib/zkfol/uair/composed.ex`), merged as 42bcecf (pull request #1) | |
| baseline mode against 0.7.0: same op count, columns, degree and proof size in bytes on four statements; 234 of 234 tests | E | `stage2/prototype/logs-probe-baseline.txt` against `logs-probe-shapes2.txt`; `logs-suite-baseline.txt` | P |
| the prototype gives each branch its own selector (k columns per k-way disjunction: 3, 4 and 11 on the register recurrences, the 7040-bit statement and Sudoku) | S, E | `stage2/prototype/prototype-elixir.patch` (`branched/3`); `stage2/prototype/logs-bench-main3.txt` (column counts) | P |
| Tables 1 and 2; the timing model | E, A | `stage2/prototype/table-sweep.md`, `table-main.md`, `table-model.md`, `bench-main*.csv`, `bench-sweep.csv`; scripts `stage2/prototype/scripts/bench.exs`, `stmts.exs` | P |
| prototype soundness checks and test suites: repository forgery examples refused under every setting; 2,520 differential forgeries over 14 runs (three seeds), the adversary choosing 0/1 selector values; prover-level forgeries including all-zero, flipped and non-Boolean selectors refused; 234 tests, failures only in exact-shape or format assertions (`EUair.pointer_bounds_have_fixed_degree`, `EUair.named_cells_are_tied`, `EFace.the_grid_feed_is_settled` under every variant; `EArrays.shared_rows` under selectors; `EUair.statement_pins_the_claim`, `EUair.a_statement_is_written_where_it_is_proved`, `EUair.a_spend_is_three_things`, `EContract.a_contract_is_a_rule_and_its_facts` under S+sel+bits, whose statements are version 3), with the checks after each failing assertion replayed and passing | E | `stage2/prototype/final/soundness-*.txt`, `final/suite-*.txt`, `logs-soundness-*.txt`, `logs-prove-*.txt`, `logs-wire-p13.txt`; script `stage2/prototype/scripts/soundness.exs` | P |
| AL heap cap at 16,000 iterations | E (log not kept) | `stage2/prototype/REPORT.md` Sections 2.1 and 8 (the first sweep log was overwritten by the rerun) | P |
| degree sweep | E | `zkfol-lowering/build/degree2.log` (first pass `degree.log`) | L |
| tier costs of one synthetic statement | E | `zkfol-lowering/build/measure.log` | L |
| width ladder under zkFOL's code parameters | E | `measure/logs/11_run_more.log`, `measure/logs/07_run_all.log` | M-zkfol |
| column-family costs, equal bits per row (thread count per ratio in `14_ratios.txt`) | E | `measure/logs/07_run_all.log`, `11_run_more.log`, `12_run_extra.log`, `14_ratios.txt` | M-bench |
| binary_poly against limb range checks | E | `zincplus-map/zcol/src/bin/range_ab.rs`, `zincplus-map/logs/range_ab.log` to `range_ab5.log` | Z |
| SHA-256 slice shape (17 constraints, degree ≤ 2) | E | `zincplus-map/logs/uair_shapes.log` | |
| Theorem 6 end to end; tightness for w = 2 to 6 | E | `theory-prime/logs/e2e_full.log`, `e2e_part2.log`, `e2e_summary.md`; `stage2/lab/logs/p2_prime.log` | |
| field table, limb thresholds, non-residues | E | `theory-prime/logs/s4_terms.log`; `stage2/referee/logs/r5_numbers.log` | |
| LogUp iff N < p; tuple lookup conditions | E | `theory-prime/logs/s5_range_lookup.log`, `s6_pointers.log`; `stage2/lab/logs/p2_prime.log` | |
| Theorem 7 and the level rule | A, E | `theory-binary/out/check_2_logic.txt`, `theory-binary/scripts/check_2b_formulas.py`; `stage2/referee/logs/r3_tower_levels.log`; `stage2/lab/logs/p3_binary.log` | |
| characteristic-2 integer gadgets; LogUp in characteristic 2 | E, S | `theory-binary/out/check_3_integers.txt`, `check_5_lookups.txt`; `literature/checks-output.txt` checks 1-4; Binius64 Blueprint pp. 13, 20-21, 55 | |
| Theorem 8 end to end | E | `theory-binary/out/check_8_run.log`, `run_all.log` | |
| gcd certificate | A, E | `theory-prime/logs/s2_conjunction.log`; `literature/checks-output.txt` check 8 | |
| footnote 37: least degree n − 1 | E | `stage2/referee/logs/r5_numbers.log` | |
| paper figures (Zinc+ abstract; BitZ abstract) | S | `stage2/bib/REPORT.md` Section 3 | |

## Appendix B. Bibliography

Entries verified in this research against a primary record (`stage2/bib/REPORT.md` in the study's
working files), except the one marked partly verified.

*The zkFOL papers*
- M. J. Gabbay. Arithmetisation of computation via polynomial semantics for first-order logic.
  Cryptology ePrint Archive 2024/954 (last revised 2026-12-17). https://eprint.iacr.org/2024/954
- M. J. Gabbay. Arithmetising logic: polynomial semantics of FOL. Journal of Applied Logics
  12(6):1481-1548, October 2025. (The Integer SNARKs draft's reference 15 gives pages 1479-1546; the
  issue's table of contents and the article's pages give 1481-1548.)
- M. J. Gabbay, A. Mendelsohn. Integer SNARKs for First-Order Logic. Draft, 29 September 2026.
- M. J. Gabbay, A. Mendelsohn. zk-SNARKs for First Order Logic. Draft compiled 18 June 2026.

*Integers through a random prime*
- A. Garreta, H. Waldner, K. Hristova, L. Dall'Ava. Zinc: Succinct Arguments with Small
  Arithmetization Overheads from IOPs of Proximity to the Integers. ePrint 2025/316; CRYPTO 2025
  (with I. Vlasov, M. Čupić, M. Klein), pp. 259-291, doi:10.1007/978-3-032-01907-3_9.
- A. Abdugafarov, A. Garreta, A. Kumar, M. Osadnik, P. Vesely, I. Vlasov, K. Z. Zheng. Zinc+: SNARKs
  for Polynomial Rings. ePrint 2026/855. https://eprint.iacr.org/2026/855
- M. Campanelli, M. Hall-Andersen. Fully Succinct Arguments over the Integers from First Principles.
  ePrint 2024/1548; PKC 2026 as "General Techniques for Building SNARKs over the Integers",
  pp. 197-230, doi:10.1007/978-3-032-26737-5_7.
- J. Chen, L. Xia, W. Nguyen, B. Bünz. Limber: Low Overhead SNARKs for Integers from Any PCS. ePrint
  2026/1635.
- R. Bloemen, A. Garreta, M. Kostrzewa, S. Londhe, L. Soukhanov, J. Wu. BitZ: proofs and commitments
  in arbitrary rings through binary fields. ePrint 2026/2141.

*Binary fields*
- B. E. Diamond, J. Posen. Succinct Arguments over Towers of Binary Fields. ePrint 2023/1784;
  EUROCRYPT 2025, pp. 93-122, doi:10.1007/978-3-031-91134-7_4.
- B. E. Diamond, J. Posen. Polylogarithmic Proofs for Multilinears over Binary Towers. ePrint
  2024/504; EUROCRYPT 2026, pp. 3-32, doi:10.1007/978-3-032-25336-1_1.
- D. Wiedemann. An iterated quadratic extension of GF(2). The Fibonacci Quarterly 26(4):290-295,
  November 1988. https://www.fq.math.ca/Scanned/26-4/wiedemann.pdf (partly verified: title, author,
  issue and pages 290 to 294 read on the scan; the last page number is illegible in its text layer).
- Binius64 Blueprint, protocol specification dated 18 December 2026, https://www.binius.xyz/spec.pdf
  (SHA-256 d5b56a3f43bfee766e61fe5bccf742569c1392abd871ed537111fc58628f19f2); Binius documentation,
  "Performance" and "Gadgets" pages, https://www.binius.xyz/building/circuits/ (fetched 2026-12-20).

*Prime-field practice, lookups, sumcheck*
- Plonky3, https://github.com/Plonky3/Plonky3 at commit 0d80373 (2026-10-26); Stwo,
  https://github.com/starkware-libs/stwo at commit d5a6afa (2026-11-30).
- U. Haböck. Multivariate lookups based on logarithmic derivatives. ePrint 2022/1530.
- S. Papini, U. Haböck. Improving logarithmic derivative lookups using GKR. ePrint 2023/1284.
- A. Gabizon, Z. J. Williamson. plookup: A simplified polynomial protocol for lookup tables. ePrint
  2020/315.
- S. Goldwasser, Y. T. Kalai, G. N. Rothblum. Delegating computation: interactive proofs for muggles.
  STOC 2008, pp. 113-122; J. ACM 62(4), 2015.
- J. T. Schwartz. Fast Probabilistic Algorithms for Verification of Polynomial Identities. J. ACM
  27(4):701-717, 1980. R. Zippel. Probabilistic algorithms for sparse polynomials. EUROSAM 1979,
  pp. 216-226.
- J. Thaler. Proofs, Arguments, and Zero-Knowledge. Foundations and Trends in Privacy and Security
  4(2-4):117-660, 2022.
- C. Papamanthou, R. Tamassia, N. Triandopoulos. Optimal Verification of Operations on Dynamic Sets.
  CRYPTO 2011, pp. 91-110, doi:10.1007/978-3-642-22792-9_6.

*Logic and arithmetisation*
- C. Lund, L. Fortnow, H. Karloff, N. Nisan. Algebraic methods for interactive proof systems. J. ACM
  39(4):859-868, 1992.
- A. Shamir. IP = PSPACE. J. ACM 39(4):869-877, 1992.
- S. Arora, B. Barak. Computational Complexity: A Modern Approach. Cambridge University Press, 2009.
- E. Grädel, V. Tannen. Semiring Provenance for First-Order Model Checking. arXiv:1712.01980, 2017.
- T. J. Green, G. Karvounarakis, V. Tannen. Provenance semirings. PODS 2007, pp. 31-40,
  doi:10.1145/1265530.1265535.
- K. M. Dannert, E. Grädel, M. Naaf, V. Tannen. Semiring Provenance for Fixed-Point Logic. CSL 2021,
  LIPIcs 183, 17:1-17:22 (arXiv:1910.07910).
- T. Godden et al. Circuitree: A Datalog Reasoner in Zero-Knowledge. IEEE Access 10:21384-21396, 2022.
- B. Gu, J. Fang, F. Nawab. PoneglyphDB: Efficient Non-interactive Zero-Knowledge Proofs for
  Arbitrary SQL-Query Verification. Proc. ACM Manag. Data 3(1), 2025.
- X. Li, C. Weng, Y. Xu, X. Wang, J. Rogers. ZKSQL: Verifiable and Efficient Query Evaluation with
  Zero-Knowledge Proofs. PVLDB 16(8):1804-1816, 2023.

*Algebra*
- C. Chevalley. Démonstration d'une hypothèse de M. Artin. Abh. Math. Sem. Univ. Hamburg 11:73-75,
  1935. E. Warning. Bemerkung zur vorstehenden Arbeit von Herrn Chevalley. Same volume, 76-83.
- A. Hurwitz. Ueber die Composition der quadratischen Formen von beliebig vielen Variablen. Nachr.
  Ges. Wiss. Göttingen, Math.-Phys. Kl., 1898, 309-316.
- J. H. Conway, D. A. Smith. On Quaternions and Octonions. A K Peters, 2003 (the 2-, 4- and 8-square
  identities of Brahmagupta-Fibonacci, Euler and Degen, and Hurwitz's theorem).
- Certicom Research. SEC 2: Recommended Elliptic Curve Domain Parameters, version 2.0, 2010 (the
  secp256k1 prime).

## Appendix C. Side conditions and parameter tables

**C.1 Cond(p)** (Route B). (C1) 2^w ≤ p. (C2) l < p. (C3) p > max(L, U) for every atom outside reify,
with [−L, U] the interval of ⟨t⟩ − ⟨t′⟩ given by I(q) = [q, q], I(cell) = I(read) = [0, 2^w − 1],
I(X) = [1, l], I(len) = [l, l], endpoint sums for +, the extreme endpoint products for ×, and
I(reify φ) = [0, B(φ)] with B(t = t′) the largest square on I(t − t′), B(φ ∧ ψ) = B(φ) + B(ψ),
B(φ ∨ ψ) = B(φ)·B(ψ). (C4) p ≥ 2^(w_R) + L_R per range check, w_R the number of bits its difference
is decomposed into; the check is complete iff U_R < 2^(w_R), and the bit length of U_R, the least such
w_R, is the width used here. (C5) Figure 2 verbatim: p exceeds the sum of the Figure 3 bounds of the
conjuncts of every AND-chain outside reify. (C6) Bits summed as in Integer SNARKs' Slogan 2: p
exceeds the length of every AND-chain (a sum of n falsity bits is zero iff all are, exactly when
n < p).

**C.2 (H_W)** (Route C). |⟨t⟩ − ⟨t′⟩| < 2^W for every atom, reify included; every range-check term in
[−2^(W−1), 2^(W−1)); w < W. Interval arithmetic gives one W for all interpretations at once.

**C.3 Faithfulness conditions.** [E] Bit decomposition is a range check iff 2^w ≤ p (void if
2^w > p). The vanishing product Π_{j≤B}(v − j) is a range check iff B < p. The tuple lookup forces
honest reads and in-range pointers iff l < p and 2^w ≤ p (table restricted to active rows), and
compressing a tuple by a + βb errs for at most |T| values of β. A bit-indexed multilinear read needs
Boolean address bits: one non-Boolean bit reaches any target value. LogUp: N < p as in Section 4.1;
in characteristic 2 use grand products. Zinc+'s rational booleanity: if |a|, |b| ≤ H and
a/b ∈ {0, 1} modulo q, then a/b ∈ {0, 1} once q > 2H, which is tight.

**C.4 Tightness of the power function's bound** (largest prime accepting a false table, field-native
encodings; searched up to twice the bound [E], none above it by the no-wraparound lemma [A]):

| w | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| bound (2^w − 1)² | 9 | 49 | 225 | 961 | 3,969 |
| largest false-acceptance prime | 7 | 47 | 223 | 953 | 3,967 |

**C.5 Route B cost per construct** [A]:

| construct | committed columns | degree | constraints | lookups | challenges | error term |
|---|---|---|---|---|---|---|
| cell, by bits | w bit columns | 2 | w + 1 | 0 | 0 | 0 |
| cell, by lookup | the cell | | 0 | 1 per column | α | LogUp, N < p |
| pointer read C_iC_j(X) | 1 read column per (i, j) | 1 | 0 | 1 tuple lookup per pointer row | β, α | l/\|K\| + LogUp |
| atom t = t′ | 0 | deg(t − t′) | inside its parent | | | |
| top-level ∧ | 0 | max | one per conjunct | | batching | (m − 1)/\|K\| |
| ∧ under ∨, challenge form | 0 | max | 0 | | one per AND-level | D_Z/\|K\| |
| ∧ under ∨, anisotropic form | 0 | doubles per level | 0 | | 0 | 0 |
| ∨, product | 0 | sum | 0 | | 0 | 0 |
| ∨, selectors (k disjuncts) | k − 1 | 1 + atom degree | Σ_i \|J_i\| | | 0 | 0 |
| negation (is-zero) | 1 or 2 | 2 or 3 | 1 or 2 | 0 | 0 | 0 |
| ∀ over rows | 0 | | | | zerocheck point | μ/\|K\| + μ(d + 1)/\|K\| |
| ∃ over rows | 1 accumulator | deg v + 1 | 1 transition, 2 boundary | 0 | 0 | 0 |
| range check t < C_i | w_R bits, or 1 column with a lookup | 2, or deg t | w_R + 1, or 1 | 0, or 1 | 0, or α | 0, or LogUp |
| limb product (n limbs) | carries | 2 | 2n column equations | range checks on limbs and carries | 0 | 0 |

**C.6 Route C cost per construct** (W-bit words, per row) [A]:

| construct | committed per row | constraints | degree | notes |
|---|---|---|---|---|
| cell C_i(X) | w bits | 0 | | Booleanity free over F_2 |
| q, len, X | 0 | 0 | | X is the row-address bits |
| t + t′, t − t′ | W carry or borrow bits | W relations (1 BitAnd) | 2 | |
| t × t′, schoolbook mod 2^W | about W(W − 1) bits | about W(W − 1) + W² | 2 | 992 / 4,032 carry bits at W = 32 / 64 |
| t × t′, IntMul (W = 64) | 128 bits | 1 IntMul | GKR | parity condition required |
| pointer read | W result bits | 2 sumchecks (degrees 2 and μ + 1) | | about 3μ challenges |
| atom | 0 | linear (XOR) | 1 | |
| ∧ under ∨, tower | 0 | field doubles | max | exact |
| ∧ under ∨, selector bits | 1 bit per disjunct | Σ n_i | 1 + atom degree | exact |
| ∨ | 0 | product | sum | |
| ¬ | 1 field element | 1 | deg + 1 | inverse witness |
| t < C_i | W borrow bits | W relations | 2 | signed comparator |
| 0 < C_j | 1 inverse | 1 | 2 | |
| lookup | multiplicity bits | grand product | | not LogUp |

**C.7 Binary polynomials in Z[X]** [E]. A product of d cells of 32 bits has X-degree at most 31d and
largest coefficient 32, 768, 21,856, 628,160 and 18,463,136 for d = 2 to 6; one Z[X] product carries
the integer product at X = 2 and the carry-less product modulo 2. Zinc+'s projecting prime has 128,
192 (above 100-bit security) or 256 bits; zkFOL uses 256.

**C.8 The SK example** (Integer SNARKs Appendix D's SK reduction: five disjuncts of 1, 2, 1, 4 and 5
atoms, with clause degrees 4, 8, 1, 2 and 1) [E, A]. Figure 2 is one constraint of degree 32; CNF
40 constraints of degree 16; the challenge identity 9 constraints of degree 16; packing 5
constraints of degree 16 with no column; selectors 13 constraints of degree 9 with 4 columns; the
best two-group hybrid ({Kred, Id, Par, Tran} packed, {Sred} alone) 7 constraints of degree 9 with one
column. The degrees come from the calculus of Section 2.4 (Figure 2: twice the sum of the clause
degrees; packing: the sum; selectors: one more than the maximum), which matched every polynomial
that was expanded; the SK polynomial itself was too large to expand.

**C.9 Protocol error of Route B** [A]. With K the challenge field (|K| ≥ 2^λ, an extension field for
31-bit primes), m constraints, μ = ⌈log2 l⌉, d the largest constraint degree and n_ptr pointer rows,

$$\varepsilon\le\frac{D_Z(\varphi)}{|K|}+\frac{m-1}{|K|}+\frac{\mu}{|K|}+\frac{\mu(d+1)}{|K|}+\sum\varepsilon_{\mathrm{LogUp}}+\frac{n_{\mathrm{ptr}}\,l}{|K|}+\varepsilon_{\mathrm{PCS}},$$

where D_Z(φ) is the total degree of the predicate in the conjunction challenges (0 for the selector,
bit and norm forms) and ε_LogUp ≤ 2(N + |T|)/|K| + ε_GKR per instance, valid only when N < p (N as
in Section 4.1; the "iff" ranges over all witnesses and assumes the table is not all of F_p; in
31-bit fields one instance must stay below about 2^31 looked-up entries, so 2^26 rows of 32 batched
columns already needs splitting). D_Z depends on how challenges are allocated: one challenge per
AND-level, used as powers, gives the power function D_Z = 3, and the false-acceptance fraction
reaches 3/p; a fresh linear challenge per binary AND node gives 2. Sharing one challenge across
AND-levels is unsound. Challenges must be drawn after every column they constrain is committed, and
Booleanising a value that depends on a challenge needs a second commitment round. Measured for the
conjunction term (power function, l = 2, w = 2, D_Z = 2): worst exact acceptance 0.1736 at p = 11
against D_Z/p = 0.1818 [E].

**C.10 Characteristic-2 gadgets and counterexamples** [S, E].
- Addition modulo 2^W (Binius64 Blueprint, Appendix A, p. 55): commit a carry word c_out, put
  c_in = c_out shifted left by one, and impose (x ⊕ c_in) ∧ (y ⊕ c_in) = c_in ⊕ c_out and
  z = x ⊕ y ⊕ c_in. Bitwise this says c_i = maj(x_i, y_i, c_(i−1)), so the carry word is unique
  (checked for all pairs at W = 8). Subtraction puts ¬x in place of x; comparison reads the final
  borrow.
- Multiplication: schoolbook with W − 1 adders (unique carries, exhaustive at W = 4), about 992
  carry bits at W = 32 and 4,032 at W = 64; or Binius64's IntMul, which checks a·b = 2^64·hi + lo
  as (g^a)^b = (g^(2^64))^hi·g^lo in GF(2^128)*, valid modulo the group order 2^128 − 1, plus the
  parity condition a·b ≡ lo (mod 2) for the one residue the group cannot see (Blueprint pp. 20-21).
  Scaled down, the identity alone admits 31 spurious (hi, lo) in GF(2^8) with 4-bit words and 511
  in GF(2^16) with 8-bit words, all with a·b = 0 and hi = lo = all ones; the parity condition
  removes them.
- Faithful wraparound: a term computed by mod-2^W gadgets equals ⟨t⟩ mod 2^W, and an atom is
  faithful iff |⟨t⟩ − ⟨t′⟩| < 2^W. Without the bound a mod-8 power function accepts 11,870 of the
  35,080 invalid tables among 60,000 random tables (6·6 = 36 stored as 4).
- LogUp: over GF(2^8) with table {0, ..., 15}, the lookups (200, 200) with multiplicity 0 satisfy
  the identity for all 239 admissible challenges, since multiplicities count modulo 2. The grand
  product Π_i(α + a_i) = Π_t(α + T_t)^(m_t) with integer exponents is sound in every characteristic
  (error at most max(n, Σ_t m_t)/|K|), and so is Plookup.
- Random conjunction for (e_1 ∧ e_2) ∨ (e_3 ∧ e_4) over GF(2^8), against the bound 2/256: with two
  challenges the worst false-acceptance fraction is 511/65,536 = 0.00780; with one challenge it is
  exactly 2/256, so the bound is tight.
- The power function per row: 4w cell bits, three read words, w carry bits for the successor, a
  full-width product (about 2w(w − 1) carry bits, 1,984 at w = 32, or one IntMul), five atoms as
  XORs, one equation over T_8 (four of degree 2 over T_6), and one inverse and one borrow chain for
  the pointer bounds. Conjunction as XOR in a single field accepts 16 (l = 1), 2,226 (l = 2) and
  2,666 (random) invalid power tables; BF_W accepts none.

## Appendix D. Glossary

**Zinc+ terms.**

- **UAIR** (uniform algebraic intermediate representation): one set of polynomial constraints over the
  current row ("up") and shifted rows ("down") of a table of columns, required at every row of a
  2^μ-row cube except the last.
- **Column families**: *int* (an integer per cell, read as a constant polynomial), *binary_poly* (a
  polynomial of degree below 32 with 0/1 coefficients, a 32-bit word), *arbitrary_poly* (degree below
  32, integer coefficients). *Public* columns are known to the verifier; *witness* columns are
  committed.
- **Ideal constraint**: `assert_in_ideal(e, I)` requires e ∈ I in Z[X]. With I = (X − a) this is
  e(a) = 0, the integer reading at a = 2; with (X^W − a) it is reduction modulo X^W − a, so (X^32 − 1)
  makes multiplication by X a rotation. `assert_zero` is the zero ideal: every coefficient vanishes.
- **Projecting prime q**: the prime that reduces integer data to F_q, drawn from the transcript after
  the commitments, so the prover cannot choose it; a *fixed* projecting prime is an option zkFOL must
  not use.
- **ψ_α projection**: evaluation of X at a random α ∈ F_q, turning polynomial claims into field claims.
- **Ideal check**: the step that combines all rows with weights eq(r, ·) at a random point r and tests
  each constraint's combined value against its ideal. The *MLE-first lane* is a faster form for linear
  constraints in a nonzero ideal.
- **CPR (combined polynomial resolver)**: the sumcheck that ties every constraint claim to the
  committed columns; it folds the constraints with powers of one challenge, and its degree is the
  largest constraint degree plus 2.
- **Sumcheck, zerocheck, MLE**: the interactive protocol proving a sum over the Boolean cube; "a table
  vanishes on the cube" checked through a random point; the multilinear extension of a table.
- **Booleanity**: a separate degree-3 sumcheck proving that bit slices of binary columns, or declared
  int bit columns, are 0 or 1.
- **Lookups** (GKR-LogUp): *Word{w}* puts int cells in [0, 2^w) and so also makes them integral;
  *BitPoly* bounds binary cells; *Selected*, *Permuted* and *Prescribed* prove multiset relations
  between selections of cells.
- **Composed read (pointer query)**: two chained sumchecks proving R(x) = V(b_1(x), ..., b_μ(x)), a
  read through committed address bits; the bits must be Boolean.
- **Point tie**: a check that a cell equals a public value, or every cell of another column.
- **Shift spec**: a virtual column whose row i is row i + k of a source column, zero past the end.
- **Bit-op virtual column**: a rotation or shift of a binary cell's coefficients, at no commitment
  cost.
- **Zip+**: the hash-based polynomial commitment over the integers; it encodes rows with an *IPRS
  code* (an integer Reed-Solomon-like code computed by an NTT without modular reduction), at rate 1/8
  with 100 column openings in zkFOL's setting. Its extractor yields rational cells of bounded height.
- **Folded commitment**: a variant that splits binary cells into halves or quarters to shrink each
  opening.
- **Tiers**: zkFOL's three instantiations of the stack with i64, 768-bit (Int<12>) and 7040-bit
  (Int<110>) int cells, chosen by the largest committed cell.

**zkFOL terms.**

- **AL**: zkFOL's witness generator. It runs the statement as clauses, and the derivation is the
  witness; a derivation stops if it exceeds a heap cap of 256M words.
- **Member, presence row, member disjunction**: each relation instance (a member) has a presence
  row in, and its predicate is in = 0 ∨ (in = 1 ∧ clause_1) ∨ ... ∨ (in = 1 ∧ clause_k), the member
  disjunction; its first branch, in = 0, is the presence branch.
- **Doubling rewrite**: a pass that turns an order-2 recurrence (Fibonacci, for example) into a walk
  over the bits of the position, using doubling formulas for a kernel pair, so the trace has
  logarithmic length; the kernel equations have degree 2 before squaring.
- **Slack, quotient and remainder cells**: the natural-number cells that spell a guard (a > b as
  a = b + 1 + s with s natural) and mod (e = m·q + r with r < m, q and r natural).
- **Limb spelling**: a natural (0 ≤ t < 2^32) written as four 8-bit limbs under Word(8) lookups,
  plus the constraint that recombines them.
- **Index pins**: the backend has no row index, so X is a committed column beside a column of ones,
  held in place by four constraints (degree 4 once squared and summed into the Figure 2 polynomial).
- **Plain and Composed reads**: a UAIR with no pointer read is Plain, its reads being shifts, ties
  to fixed cells, or reads aimed at an address and spelled with committed columns; a UAIR with
  pointer reads C_iC_j(X) is Composed, and hands them to Zinc+'s pointer query, with address bits
  kept Boolean by (b² − b)² inside the polynomial (on zkFOL main also a row back; Section 3.3).
- **GT and the GT face**: Glamorous Toolkit, the live environment that displays zkFOL's statements;
  the face (zkFOL `lib/zkfol/face.ex`) shapes a statement's rows for those views.
