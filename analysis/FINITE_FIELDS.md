# zkFOL Plus - Arithmetising First-Order Logic over Prime and Binary Fields

*What zkFOL's logic needs from a field*

Modulus zkFOL. Technical paper, 20 December 2026; revised 23 December 2026.

## Abstract

Integer SNARKs (Gabbay and Mendelsohn) arithmetise first-order logic over the integers: truth maps
to 0, an equation t = u to (t − u)², conjunction to a sum and disjunction to a product. Most fast
proof systems compute in a finite field instead, where a sum of squares can vanish without any of
its terms vanishing. We show what the logic needs from the field beneath it, and we give
compilations of the same logic to fixed prime fields and to binary fields, each with a soundness
and completeness theorem, its side conditions and its costs. Among the logical connectives only
conjunction must be redesigned. We classify exact conjunctions by the resource they spend
(constraints, randomness, witness columns, degree or field size) and give lower bounds that explain
the trade-offs. One principle covers every construction: conjunction packs atoms as coordinates in
an extension without zero divisors, disjunction multiplies there, and the sum of squares of the
integer semantics is the norm of that packing for conjunctions of up to 2, 4 or 8 atoms. We also
show that Zinc+, which checks integer identities modulo a large prime drawn after the commitments,
needs no new semantics beyond the integrality of the cells a formula reads, and that its
binary-polynomial columns are read as integers by evaluation at X = 2, which is the mkQ map of
Integer SNARKs. Finally, we give a constraint shape for zkFOL, with one constraint per top-level
conjunct and clause selectors for disjunctions. In a prototype on Zinc+ it about halves the prove
time of the longest trace we measured there, on four threads, while giving the same verdict on every
trace we tested. zkFOL Plus, which builds on zkFOL, implements this shape and proves statements in
it over prime fields, with Plonky3, Stwo and halo2, and over a binary field, with Binius64.

**Keywords:** first-order logic, arithmetisation, SNARKs, integer semantics, finite fields, binary
fields, Zinc+

## 1. Introduction

### 1.1 Background and question

zkFOL proves statements of first-order logic with SNARKs. Its logic is that of Integer SNARKs, a
compositional translation of first-order logic into arithmetic over the integers: a true statement
has value 0, an equation t = u has value (t − u)², conjunction and universal quantification add, and
disjunction and existential quantification multiply. Every value is a natural number, so a sum is 0
exactly when each of its terms is, and the translation is exact.

zkFOL proves these integer identities on Zinc+, which checks them modulo a 128- to 256-bit prime
(256 bits in zkFOL) drawn from the transcript after the witness is committed. Most fast proof systems
instead fix a field in advance: the 31-bit primes of Plonky3 and Stwo, the 64-bit Goldilocks prime
of Plonky3, or the binary fields of Binius. In a fixed field arithmetic wraps, and the translation is
no longer exact. Over F_5, for example, 1² + 2² = 0, so the false statement "1 = 0 and 2 = 0" would
be accepted. This paper asks what the logic needs from the field beneath it, and what it costs to
provide it.

### 1.2 Contributions

1. **What the semantics needs from a field (Sections 2.1 to 2.3).** We show that the integer
   semantics is a positive semiring semantics, that no finite field is positive, and that among the
   connectives only conjunction must be redesigned. An exact conjunction spends one of five
   resources: constraints, randomness, witness columns, degree or field size. Theorem 1 gives degree
   lower bounds for conjunction and disjunction and field sizes at which one equation suffices
   for bounded atoms; disjunction has no such escape, and always costs degree or columns.
2. **Packing and norms (Section 2.4).** Conjunction packs the conjuncts as coordinates in an
   extension without zero divisors (Z[θ], F_{p^m} or the binary tower), and disjunction multiplies
   there (Proposition 2). The sum of squares of the integer semantics is the norm of this packing in
   the Gaussian integers, quaternions or octonions. Each route below either keeps the natural
   numbers and fingerprints them modulo a random prime, or keeps disjunction as a product in a
   domain and replaces conjunction as a sum by an exact conjunction.
3. **Integers modulo a transcript prime (Sections 3.1 and 3.2).** We show that Zinc+ already checks
   the integer semantics when the cells a formula reads are integral (Proposition 3), and that its
   binary-polynomial columns are read as integers by evaluation at X = 2, the mkQ map of Integer
   SNARKs, under four conditions (Theorem 4).
4. **A constraint shape for zkFOL (Sections 3.4 and 3.5).** zkFOL emits one constraint per
   statement, the whole Figure 2 polynomial of Integer SNARKs, of degree 6 on the register
   recurrences and 12 on the doubling kernels. We give a shape with one constraint per top-level
   conjunct and clause selectors for disjunctions (Theorem 5), which lowers the degree to 2 (3 on
   the kernels). On Zinc+ it takes the 8,192-row register recurrence from 2,062.1 ms to 992.8 ms, or
   1,026.0 ms with protocol booleanity as well, with proofs 5% to 7% larger, and it gives the
   baseline's verdict on 2,520 differential forgeries (env P).
5. **Fixed prime fields (Section 4).** We compile the logic to an AIR over F_p that is sound and
   complete under explicit conditions on the prime, the cell width and the trace length (Theorem 6
   and Cond(p)). Disjunction stays a product, an equation loses its square, and order becomes
   bit-decomposed differences or lookups. The power function needs p > (2^w − 1)², which gives 32-bit
   cells over Goldilocks and 15-bit cells over the 31-bit fields.
6. **Binary fields (Section 5).** In the binary tower, V(φ ∧ ψ) = V(φ) + X_h V(ψ) in the next field
   is an exact and deterministic conjunction (Theorem 7), which makes the indeterminate of 2024/954
   Remark 6.1.1 algebraic. Disjunction stays a product, and the cost moves to integer arithmetic and
   to lookups, for which we give a compilation with its side conditions (Theorem 8).

### 1.3 Status of the results

The eight numbered results are Theorems 1 and 4 to 8 and Propositions 2 and 3. Theorems 5 and 7
come with proofs of their main statements, Theorem 6 with a proof sketch, and the others with
arguments. All of them except Proposition 3 were also checked by computer on small cases; for
Proposition 3 we computed the numerical bounds. We measured Section 3.4's constraint shape on a
prototype against zkFOL 0.7.0. Appendix A maps each claim to its evidence.

**What zkFOL Plus implements.** zkFOL Plus (https://github.com/Modulus-zkFOL/zkFOL-Plus) builds on
version 0.7.0 of zkFOL, the compiler by Jeremy Ornelas and Murdoch J. Gabbay. As of 23 December 2026
it implements the constraint shape of Section 3.4, (a) with (b), and proves statements in that shape
over prime fields (Route B, Section 4) and over a binary field (Route C, Section 5). Route B runs on
Plonky3 over Goldilocks or KoalaBear, on Stwo over Mersenne31 and on halo2 over the scalar field of
the curve Pallas. Route C runs on Binius64, on 64-bit words over the field of 2^128 elements. Both
routes use clause selectors, one per branch. The tower conjunction of Theorem 7 and the packed and
challenge forms of Section 2.4 are not implemented. Each statement gives a bound for every column,
and before the verifier reads a proof it recomputes from the statement that no constraint can wrap
around (Sections 4.1 and 5). Zinc+, which proves over the integers (Route A, Section 3), remains the
default prover and takes the single constraint of Section 3.3. Section 7 says what is left open.

### 1.4 Organisation

Section 2 sets out what the integer semantics needs from a field. Sections 3, 4 and 5 treat three
routes: integers modulo a transcript prime (Route A), fixed prime fields (Route B) and binary fields
(Route C). Section 6 relates the work to the literature, Section 7 describes future work, and Section
8 lists open questions. Appendix A gives the experimental setup and the evidence for each claim,
Appendix B the bibliography, Appendix C the side conditions and parameter tables, Appendix D a
glossary of Zinc+ and zkFOL terms, and Appendix E implementation notes for zkFOL.

### 1.5 Notation and conventions

[φ] is the value of the integer semantics of Integer SNARKs Figure 3 (2024/954 writes the same
brackets for its univariate semantics), ⟨φ⟩ is the enriched polynomial of Integer SNARKs Figure 2,
whose value at a row is [φ], and V(φ) is the value of any other encoding. "Figure 2 verbatim" means
⟨φ⟩ used unchanged as the constraint. "Integer SNARKs" is Gabbay and Mendelsohn's draft of 29
September 2026 (`paper/fol-zinc.pdf` in the zkFOL Plus repository), and "2024/954" is ePrint
2024/954. zkFOL is version 0.7.0 as it stands at commit 738a0a3 of that repository, which emits the
constraints of the release and already has this project's contracts and settings for Zinc+. zkFOL
Plus is the repository's main branch on 23 December 2026 (b89b597). Zinc+ is the commit that both
pin, ad21f9e in this project's fork of it (https://github.com/Modulus-zkFOL/zinc-plus).
Every measured figure carries the tag of the environment it ran in (P, L, Z, M-bench or M-zkfol),
defined in Appendix A; figures from the repository's README carry its date, and figures quoted from
papers are the papers' own.

## 2. What the integer semantics needs from a field

This section identifies the property of the natural numbers on which the integer semantics relies,
follows it into finite fields construct by construct, and classifies what can replace it where it
fails.

### 2.1 Positivity

A commutative semiring is *positive* when it is zero-sum-free (a + b = 0 ⇒ a = b = 0) and has no
zero divisors; equivalently, its zero test is a homomorphism to the Booleans (Dannert, Grädel, Naaf
and Tannen). The integer semantics of Integer SNARKs Figure 3 is a semiring semantics: we argue that
[φ] is the Grädel-Tannen N-semantics of nnf(¬φ) when an equation t = t′ is read as a relational atom
with provenance (t − t′)² (Grädel and Tannen themselves give equality atoms the values 0 and 1), and
we checked this by computer on 3,000 random sentences. It follows that "[φ] = 0 iff φ holds" is the
positivity of N, and that, by the Fundamental Property (Grädel and Tannen, Proposition 5), reduction
modulo q, a semiring homomorphism, commutes with the semantics. Reduction does not preserve truth,
however, because no finite field is positive: the only nonempty, additively closed, zero-sum-free
subset of F_p is {0}.

### 2.2 What survives and what fails

For each construct of the translation, the following table gives the property it uses, whether it
survives in F_p and in characteristic 2, and a minimal counterexample where it fails. We checked the
counterexamples by computer.

| construct (Integer SNARKs Figures 2, 3; 2024/954 Figure 2) | property used | in F_p | in characteristic 2 | minimal counterexample |
|---|---|---|---|---|
| φ ∨ ψ and ∃ as products | no zero divisors | survives | survives | none (fails in Z/4: 2·2 = 0) |
| t = t′ as a difference | reduced ring | survives; the square only doubles degree | survives; (a − b)² = a² + b² | none |
| φ ∧ ψ and ∀ (over rows) as sums | zero-sum-free | fails | fails | F_2: 1 + 1 = 0 |
| two atoms as x² + y² | anisotropy | only for p ≡ 3 mod 4 | fails | F_5: 1² + 2² = 0 |
| three or more squares | anisotropy | fails for every odd p | fails | F_3: 1² + 1² + 1² = 0 |
| range checks by order | translation-invariant order | fails | fails | no such order on F_p or GF(4) |
| terms +, ×, constants | Z embeds in the values | wraps above p | collapses to parity | power function, 3-bit cells: 7·7 ≡ 2 (mod 47); 3·3 = 5 in GF(2^8) |
| natural(t) as four 8-bit limbs | p > 2^32 | vacuous for p ≤ 2^32 | the weights 2^(8k) vanish | zkFOL's own forged "13 mod 7919 = 7932" passes its polynomial and limb checks over BabyBear and Mersenne31 |

Among the logical connectives, then, only conjunction must be redesigned. We argue that Figure 2
evaluated verbatim modulo p needs p above the largest sum at an AND node: for the power function,
p > (2^w − 1)^4 + 2^(2w) + (2^w − 1)², a bound of 2,514 at w = 3. Below this bound we found by
computer that false whole tables are accepted up to p = 53 at w = 2 (for example, 3^0 = 2) and up to
p = 2,417 at w = 3 (for example, 7^6 = 0).

### 2.3 Five resources for conjunction

We first bound from below the degree of an exact conjunction and of an exact disjunction, and give
field sizes at which one equation suffices for bounded atoms.

**Theorem 1 (lower bounds).** (a) If f ∈ F[v_1, ..., v_k], F a finite field, vanishes exactly at
v = 0 on all of F^k, then deg f ≥ k (Chevalley-Warning), and the norm form of F_{q^k}/F_q attains k.
(b) If f vanishes exactly where Π_i v_i = 0, then deg f ≥ k, also on every box of values
containing 0. (c) Part (a) needs atoms ranging over all of F^k. If every |v_j| ≤ B, as for atoms
over range-checked cells, one deterministic equation suffices once p is large:

$$\sum_{j=1}^{k}(2B+1)^{j-1}v_j=0 \text{ in } \mathbb F_p \iff v=0,\quad\text{exactly when}\quad p>\frac{(2B+1)^k-1}{2},$$

and the sum of squares Σ_j v_j² (degree 2 for every k) is exact for every p > kB².

*Status.* Argued; checked by computer on small cases.

The bound of (a) counts atom values. For atoms that are polynomials in n free cells the
Chevalley-Warning count is n, which can be smaller than k: we checked by computer an example with
five atoms over two cells, which admits a single equation of degree 2.

An exact conjunction therefore uses one of five resources:

- **Constraints**: one per conjunct.
- **Randomness**: the form Z[φ] + Z′[φ′] of 2024/954 Remark 6.1.1(1), which is exact as a polynomial
  identity with one challenge per AND-nesting level used as powers,

  $$V(\varphi_1\wedge\dots\wedge\varphi_k)=\textstyle\sum_{j=1}^{k}\Lambda_d^{j-1}V(\varphi_j),$$

  with error D_Z/|K| over the challenge field K, D_Z being the total degree in the challenges
  (Appendix C.9). One challenge shared across levels is unsound (Section 4.4).
- **Witness columns**: an inverse witness, which turns a value into a falsity bit
  ({v·w = f, v(1 − f) = 0}), and clause selectors.
- **Degree**: norm forms such as x² − n·y² with n a non-residue (Figure 2's two squares when
  p ≡ 3 mod 4).
- **Field size**: bounded atoms and p above the bound of (c). Zinc+'s random 256-bit prime supplies
  this resource for Figure 2's conjunction, probabilistically.

Disjunction has no such escape: by (b), a k-way disjunction costs degree k or extra columns.

### 2.4 Packing and norms

One principle covers every route in this paper: conjunction packs the conjuncts as coordinates in an
extension without zero divisors, and disjunction multiplies there.

**Proposition 2 (packing).** Let R be an integral domain and A an R-algebra, free with basis
ω_1, ..., ω_m and without zero divisors (not necessarily commutative or associative); put
π(v) = Σ_j v_j ω_j. Then π(v) = 0 iff v = 0, and a product of elements of A (in any bracketing) is 0
iff a factor is. Hence ∨_{i≤k} ∧_{j≤m_i} (v_ij = 0), every m_i ≤ m, holds iff the m coordinates of
Π_i π(v_i) vanish, and each coordinate is k-linear in the atoms. If N : A → R is multiplicative and
vanishes only at 0, the single equation N(Π_i π(v_i)) = Π_i N(π(v_i)) = 0 is equivalent.

*Status.* Argued; checked by computer on the instances below.

The instances are as follows. Their universal statements are argued here or standard, and our
computer checks covered the ranges given.

- **Z[i]** with N(x + iy) = x² + y², checked by computer. Figure 2's value of
  (e_1 ∧ e_2) ∨ (e_3 ∧ e_4) is a norm,

  $$(e_1^2+e_2^2)(e_3^2+e_4^2)=N\big((e_1+ie_2)(e_3+ie_4)\big),$$

  so the two degree-2 equations e_1e_3 − e_2e_4 = 0 and e_1e_4 + e_2e_3 = 0 replace one of degree 4,
  with no extra column.
- **Z[x]/(f)** for every monic f irreducible over Q, of any degree m (for example θ^m = 2), since
  Z[x]/(f) lies in a number field. By computer we found no zero divisor among small coordinates in
  any such ring we tried, and we found one for every reducible f we tried.
- **Quaternions and octonions** (m = 4, 8). Their norms are sums of 4 and 8 squares (Euler, Degen).
  It follows that Figure 2's value of a disjunction of conjunctions of at most 4 (or 8) atoms is the
  norm of the packed product, which we also checked by computer on random disjunctions. By Hurwitz's
  theorem a composition formula (x_1² + ... + x_m²)(y_1² + ... + y_m²) = z_1² + ... + z_m², with
  each z_l bilinear, exists only for m = 1, 2, 4 and 8. Beyond 8 atoms Figure 2's value is therefore
  the norm of no packing into an m-dimensional algebra (the product with m² coordinates, which is
  CNF, always exists), while Z[θ] packs any width.
- **F_{p^m} over F_p**, where f must be irreducible modulo p. The polynomial x² − n with n a
  non-residue works for every odd p (checked by computer for p < 200). Z[i] mod p fails for
  p ≡ 1 mod 4 (checked by computer; for example, (1 + 2i)(1 + 3i) ≡ 0 mod 5). The polynomial x^4 + 1
  factors modulo every prime (checked by computer for the primes below 1,000). Quaternions and
  octonions have zero divisors over every F_p, since their norm forms are isotropic there (checked
  by computer for p ≤ 7). The norm forms of Section 2.3 are the norms of these packings.
- **The binary tower** (Section 5), which is a degree-2 packing at each level.
- **Kronecker packing** (θ = 2B + 1), which is Theorem 1(c), the same move as mkQ's evaluation at 2.

The challenge form is packing in the polynomial ring Z[λ] without reduction: reducing modulo an
irreducible f of degree m leaves m constraints, and a random λ leaves one, at error degree/|K|.

For a disjunction of k clauses, each a conjunction of m atoms of degree δ, the encodings cost as
follows. We checked the encodings by computer in 39 exhaustive checks, and argue their costs in
general.

| encoding | constraints | degree | extra columns | randomness |
|---|---|---|---|---|
| Integer SNARKs Figure 2 | 1 | 2kδ | 0 | none |
| CNF (∨ distributed over ∧) | m^k | kδ | 0 | none |
| packing in Z[θ] or F_{p^m} | m | kδ | 0 | none |
| challenge form | 1 | kδ | 0 | one challenge per AND-level |
| selectors (Theorem 5) | km | δ + 1 | k − 1 | none |
| selectors over ⌈k/g⌉ groups of g packed clauses | ⌈k/g⌉·m | gδ + 1 | ⌈k/g⌉ − 1 | none |

For the power function of Integer SNARKs Appendix D (clauses of 2 and 3 atoms), Figure 2 gives one
constraint of degree 6; packing in Z[2^(1/3)] gives three of degree 3 and no column; and selectors
give five of degree 3 and one column. The SK example is in Appendix C.8.

## 3. Route A: integers modulo a transcript prime

Route A keeps the integer semantics and checks its identities on Zinc+ as it is, modulo a prime
drawn from the transcript. Sections 3.1 and 3.2 set out what the soundness of this route rests on,
Section 3.3 describes what zkFOL emits, and Sections 3.4 to 3.6 give a constraint shape for zkFOL,
our measurements of it and the limits of these encodings. Appendix D explains the Zinc+ and zkFOL
terms.

### 3.1 Integer identities modulo a transcript prime

Zinc+ commits the witness columns, draws a prime q from the transcript, combines the rows with
weights eq(r, ·) at a random point r into one claim per constraint, tests each claim against its own
ideal (the ideal check), and ties the claims to the commitments in one sumcheck that folds the
constraints with powers of a later challenge (Appendix D). The random combination over rows of
Integer SNARKs Remark 34 is this eq(r, ·) weighting (structured weights, error μ/q rather than 1/q,
with μ = ⌈log2 l⌉ the number of row variables for a trace of length l). The fold batches claims that
have already been tested one by one, so it plays the part of Z and Z′ in 2024/954 Remark 6.1.1 only
for top-level conjuncts: UAIR constraints contain no challenge symbols.

**Proposition 3 (integer identities modulo a transcript prime).** Fix the extracted witness. If at
some row other than the last a constraint's value (its numerator, for rational cells) is an integer
R ≠ 0 with |R| < 2^h, then for q uniform among λ-bit primes

$$\Pr_q[q\mid R]\le\frac{\lfloor h/(\lambda-1)\rfloor}{P_\lambda},\qquad P_\lambda\approx\frac{2^{\lambda-1}}{\lambda\ln 2};$$

when q does not divide R, the ideal check accepts with probability at most μ/q, the later steps add
terms of order dμ/q, and the commitment adds its proximity error. Here P_λ is the number of λ-bit
primes and d the largest constraint degree. For a 510-bit R the first term, the displayed bound, is
2^−118.5, 2^−182.9 and 2^−246.5 at λ = 128, 192 and 256.

*Status.* Argued; the numerical values were computed.

*Integrality.* The extractor of Zip+, the polynomial commitment of Zinc+, yields rational cells
(Zinc+ `README.md:52`) of bounded height (the Zinc+ repository note
`docs/limber-2026-1635-sound-row.md:36`; we have not read the extraction theorem of the Zinc+
paper). Word lookups on int columns make cells integral (Zinc+ `README.md:52`). So does booleanity
on binary or declared bit columns once q > 2H, for cells of height at most H, which we argue and
have checked by computer (Appendix C.3). Integer SNARKs assumes integer witnesses (the paragraph
after Remark 10, and the proof of Lemma 30). Its Figure 2 stays exact over Q, since squares are
non-negative and Q has no zero divisors, so Proposition 3 gives a Q-valued model whose looked-up and
Boolean cells are natural. It gives an N-model, as in Integer SNARKs Theorem 19, when every cell
that φ reads is forced in this way, or when every Q-model of the statement yields an N-model.

*Degree and error.* The worst-case error over false traces grows with the constraint's magnitude,
which in bits is about the degree times the cell width, so a lower degree also lowers this worst
case. For the power function with 32-bit cells we computed coefficient-sum bounds of 2^194 for
Figure 2, 2^97 with packing and 2^66 with selectors. In 210,000 trials (150 false tables for each of
35 statement-encoding pairs, each table tried against 20 fresh 31-bit and 20 fresh 61-bit primes;
values of at most 60 bits) no false table vanished.

*Pinned primes.* Route A rules out a prime that is pinned in advance. A pinned prime voids the
sum-of-squares conjunction once atom values can reach about √p, since three squares are isotropic
modulo every odd prime (Section 2.2), and Zinc+'s own code also warns against pinning.

### 3.2 Binary-polynomial cells and evaluation at 2

**Theorem 4 (mkQ is evaluation at 2).** For a bit string s, b2int(s) = S(2) with
S(X) = Σ_ν s_ν X^(ν−1) (Integer SNARKs Definition 2), so mkQ^x_F(P) = ev_2(P̂) for every enriched
polynomial P, where P̂ replaces each cell and pointer read by the binary polynomial of its bits. As
Z[X]/(X − 2) ≅ Z, a judgement is valid iff at every row ⟨φ⟩ with binary_poly cells lies in (X − 2)
and the range checks hold (Integer SNARKs Corollary 28). For wider values v = Σ_k 2^(32k)·ψ_2(c_k)
over 32-bit cells, with ψ_2 the evaluation at X = 2, E′(c) ∈ (X − 2) iff E(v) = 0 over Z, where E is
an integer polynomial in such values and E′ is E with each value replaced by the same combination of
its cells.

*Status.* Argued; checked by computer on small cases.

We argue that on Zinc+ this carries over Theorems 19 and 27 and Corollary 28 of Integer SNARKs under
four conditions: (i) cells have at most 32 bits, or are split into 32-bit limbs; (ii) every cell
column lies inside the protocol's booleanity set (public binary columns are supplied by the
verifier, so the protocol does not need to check them); (iii) pointer-read cells have a read argument
(Zinc+'s composed reads currently take int columns); (iv) the constraints B(B − 1) = 0 move into the
protocol's degree-3 booleanity group. The limit of 32 coefficients applies to cells and leaves the
X-degree of constraints free: a product of d cells reaches X-degree 31d, which the ideal check
handles at linear cost. For the power function with 32-bit cells we computed that |⟨φ_pow⟩| stays
below 2^193 (the coefficient-sum bound used in Section 3.1 gives 2^194). Zinc+ lifts bitwise facts
(XOR, AND, rotations) to Z[X] with overflow witnesses, since 2 is a unit after projection, and we
checked these lifts by computer; zkFOL's logic needs only the integer reading.

*Where Zinc+'s speed comes from.* We attribute Zinc+'s speed to the density and shape of its
arithmetisation and to its protocol choices, rather than to cheap bits: one cell per 32-bit word,
free rotations, 32-bit addition as one linear (X − 2) constraint, many low-degree constraints (the
SHA-256 slice has 17, of degree at most 2), a faster ideal-check path for linear constraints (the
MLE-first lane), an integer NTT encoder, folding and rate 1/8. The attribution rests
on Zinc+'s code and on our measurements of components; we did not re-run Zinc+'s showcase itself
(Section 3.5). In those measurements a binary_poly column cost 2.4x to 3.9x an i64 int column to
prove, though 2.2x to 2.9x less than the 32 one-bit int columns (without booleanity constraints) it
would replace; the upper ends, 3.9x and 2.9x, come from single-threaded runs (env M-bench). Width
matters more: a 7040-bit int column cost 1,578x an i64 column to commit (env M-zkfol).

### 3.3 What zkFOL emits

zkFOL emits one constraint per statement, the Figure 2 polynomial, as a postfix program that its
native bridge to Zinc+ (the NIF) interprets into one assert_zero over int columns. Range checks are
lookups: natural(t), meaning 0 ≤ t < 2^32, is four 8-bit limbs under Word(8), and guards and mod add
natural slack, quotient and remainder cells. The predicate of a relation instance is the member
disjunction in = 0 ∨ (in = 1 ∧ clause_1) ∨ ..., of degree 2 + Σ_i max(2, d_i), with d_i the degree of
⟨clause_i⟩; its first branch, in = 0, is the presence branch. Pointer reads use Zinc+'s pointer
query, with address-bit booleanity (b² − b)² inside the polynomial. Cells are committed as integers
at one of three tiers (i64, 768-bit, 7040-bit). A cell's 32 coefficients do not cap the degree: we
checked by computer that a constraint of degree 64 proves and verifies, and that forged traces are
refused at every degree we tried.

Since version 0.7.0, zkFOL Plus has made three main changes to what is emitted. First, it also
states a pointer's bounds a row back, address-bit booleanity included (pull request #1, commit
1fe76b5), so that they hold on the cube's last row, where the UAIR's constraints are not required
(Appendix D). No statement emitted at that commit read that row's address bits or read result, so no
proof changed meaning (commit 1fe76b5); pointer statements grow at an unchanged degree. We measured
the pointer statement of Table 2 on 0.7.0, before this change. Second, a natural has up to 62 bits
where it had 32 (commit 4b3ec1a). For Zinc+ its limbs have 8 to 13 bits, and it has up to 55 bits
from 512 steps on and up to 52 from 2,048. Third, the emitter writes either the single constraint of
this section, for Zinc+, or the shape of Section 3.4, for the provers over a field (Section 1.3).

### 3.4 A constraint shape and its soundness

We propose a constraint shape, defined by (a) and (b), to replace zkFOL's single constraint at the
i64 cell tier. zkFOL Plus emits it for its provers over a field, and Zinc+ still takes the single
constraint (Section 1.3). We also consider two options, (c) as an addition to that shape and (d) as
an alternative to (b). Section 3.5 measures four combinations of (a) to (d).

(a) **One constraint per top-level conjunct**, unsquared where nothing sums it: t = u becomes t − u,
a disjunction is the product of its branches, and a conjunction under a disjunction keeps Figure 2's
sum of squares. Over Z these constraints vanish exactly where Figure 2 does, since a sum of
non-negative values is 0 iff each of them is, and Z has no zero divisors. The squares must stay
under every remaining sum: without them, as we checked by computer, the power function accepts cells
(2, 2, 0) with reads (0, 1, 1). Splitting does not lower a disjunction's degree; in the prototype,
zkFOL's maximum degree moved from 6 to 5 only because the presence branch in = 0 loses its square
(Table 2).

(b) **Clause selectors.** Each branch of a disjunction gets a selector that multiplies the atoms of
that branch, and the system of Theorem 5 replaces the product of the branches.

**Theorem 5 (selectors without Booleanity).** Over any integral domain (Z, Q, F_p) the system
Σ_{i≤k} s_i = 1, s_i·v_ij = 0 (all i, j) is solvable iff ∨_i ∧_j (v_ij = 0). Booleanity is not
needed, k − 1 columns suffice (s_k = 1 − Σ_{i<k} s_i), nested disjunctions sum their selectors to the
enclosing one, and the degree is one more than the largest atom's.

*Status.* The proof below covers the equivalence, the other claims are argued, and we checked the
theorem by computer on small cases.

*Proof.* If no disjunct holds, each has some v_ij ≠ 0, which forces s_i = 0 against Σ s_i = 1; if
disjunct i holds, take s = e_i. ∎ Since Q is a domain, the theorem also covers rational extraction.

(c) **Pointer bits under protocol booleanity.** The protocol's booleanity check takes the place of
(b² − b)²; this needs a statement format that lists bit columns.

(d) **Packing in Z[θ]**, with θ^m = 2 (Proposition 2). It has half Figure 2's degree and adds no
column.

### 3.5 Measurements

We built a prototype that changes only zkFOL's emitter and the NIF's interpreter (several roots,
optional bit columns), so the baseline and every variant ran on one NIF build, interleaved. In
baseline mode the patched tree emitted the same UAIR as 0.7.0 (same op count, columns and degree) and
gave proofs of the same size in bytes on four statements, and it passed all 234 tests, including
their exact-shape assertions. The settings are **B**, the compiler of 0.7.0; **S**, with (a);
**S+sel**, with (a) and (b); **S+sel+bits**, with (a), (b) and (c), and with the selectors also under
protocol booleanity; and **S+pack**, with (a) and (d). Table 1 gives one statement at three lengths,
and Table 2 gives six statements.

**Table 1.** Fibonacci by registers modulo 7919 (guards and mod): median prove time of B, and ratios
to it, over 7 interleaved rounds (env P). Verify time stayed within 8% of B for S, S+sel and
S+sel+bits (S+pack 0.88x to 0.96x); the interquartile ranges of B and S+sel+bits were disjoint at
every length.

| rows | B (ms) | S | S+sel | S+sel+bits | S+pack | proof bytes, S+sel+bits / B |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 279.7 | 0.73 | 0.55 | 0.58 | 0.97 | 1.058 |
| 4,096 | 1,033.5 | 0.72 | 0.50 | 0.50 | 0.95 | 1.069 |
| 8,192 | 2,062.1 | 0.71 | 0.48 | 0.50 | 0.93 | 1.057 |

**Table 2.** Six statements from the examples in zkFOL's repository: ratio of median prove time to B,
range over three runs of 21 interleaved rounds (env P).

| statement | rows (cube) | cell tier | max degree B / S / S+sel | S | S+sel | proof bytes S+sel / B |
|---|---:|---|---|---|---|---:|
| Fibonacci by registers, n = 89 | 128 | i64 | 6 / 5 / 2 | 0.81 to 0.88 | 0.77 to 0.85 | 1.059 |
| Fibonacci mod 7919 by doubling, n = 10,000 | 16 | i64 | 12 / 11 / 3 | 0.80 to 0.87 | 0.70 to 0.78 | 1.037 |
| Fibonacci by registers mod 7919, 1,000 steps | 1,024 | i64 | 6 / 5 / 2 | 0.70 to 0.74 | 0.52 to 0.57 | 1.051 |
| Sudoku 9 × 9 | 16 | i64 | 6 / 5 / 2 | 0.94 to 1.03 | 0.89 to 0.98 | 1.148 |
| pointer hops (6 composed reads) | 8 | i64 | 6 / 5 / 2 | 0.98 to 1.04 | 0.94 to 1.02 | 1.084 |
| exact Fibonacci by doubling, n = 10,000 | 16 | 7040-bit | 12 / 11 / 3 | 0.88 to 1.04 | 1.10 to 1.23 | 1.378 |

*Timing model.* At a fixed length we model prove time as T ≈ a + b·(d + 2)·ops, with d the largest
constraint degree (d + 2 is the degree of Zinc+'s constraint sumcheck) and ops the program length.
Fitted on our measurements of B and S+sel+bits (env P), the model predicts the other settings within
5.5% from 1,024 to 8,192 rows, and the constraint term is 57% to 68% of B's time. On the register
recurrence selectors cut (d + 2)·ops from 4,024 to 1,044 and the split cuts it to 2,205. Packing cuts
it only to 3,440, because the program is a tree without shared subexpressions and expanding products
multiplies its length (16x to 20x on the doubling kernels, where packing was 1.67x to 2.88x slower
than B). We attribute the growth of the gain with length to this term, which scales with the rows,
while commitments, openings and lookups dominate at 8 to 16 rows.

*Selector columns.* At the 7040-bit tier, where selectors made proving slower than B (Table 2), each
0/1 selector column is committed at full width, about 89 KB of proof per column. The prototype gives
every branch of a disjunction its own selector and keeps the constraint Σ_j s_j = s_above, with
s_above the enclosing selector or 1 at the top level, so a k-way disjunction costs k columns (we
counted 3 on the register recurrences, 4 on the 7040-bit statement and 11 on Sudoku). Theorem 5 needs
only k − 1, and in a member disjunction the presence cell can serve as a selector: in·(in − 1) = 0
and in·e = 0 for each atom e of the one live clause, or clause selectors summing to in when several
clauses are live. It follows that the measured column and proof-size overheads are upper bounds, and
the 7040-bit penalty may shrink or vanish; we measured neither leaner form. S+sel+bits and S+sel are
within each other's run-to-run spread, and S+sel's proofs are slightly smaller; by Theorem 5,
selector booleanity is not needed.

*Soundness checks.* The repository's forgery examples and the forged cell traces we sent to the
prover got the baseline's verdict, and so did 2,520 random cell forgeries with the adversary choosing
0/1 selector values. Forged selectors sent to the prover (all zero, flipped, and a non-Boolean +1/−1
pair), which have no baseline counterpart, were refused, and non-Boolean selectors in general are
covered by Theorem 5. At the polynomial level Sudoku's constraint accepted 23 to 25 of its 30 cell
forgeries in the baseline and the prototype alike. Its lookups are what refuse such forgeries, as the
two forged Sudoku traces sent to the prover show, while those 23 to 25 were checked at the polynomial
level only. The only test failures under the variants were exact-shape or wire-version assertions and
the display of selector rows in zkFOL's Glamorous Toolkit (GT) face (Appendix A).

Table 3 reports the cost of degree and width on Zinc+, measured outside the prototype.

**Table 3.** Degree and width on Zinc+, measured in the environments of the last column.

| measurement | result | env |
|---|---|---|
| one constraint of degree d, 1,024 rows × 4 columns: median prove ms at d = 1, 8, 16, 32, 64 | 31.5, 69.9, 152.6, 442.0, 1,684.2; proof bytes exactly 71,545 + 320(d − 1) | L |
| one synthetic statement, 1,024 rows × 4 columns, at the i64 / 768-bit / 7040-bit tiers | 71,545 / 179,257 / 1,038,777 bytes; prove 14.5 to 14.6 / 131.0 to 139.3 / 3,552.1 to 5,925.9 ms (two samples) | L |
| one column at 2^12 rows under zkFOL's code parameters | commit: 768-bit 50x and 7040-bit 1,578x an i64 column; 7040-bit opens 37x slower, proof 15.9x | M-zkfol |
| 8 naturals per row: binary_poly words under booleanity against zkFOL's 4 × 8-bit limbs under Word(8) | binary proofs 2.2x (2^11 rows) and 2.7x (2^13) larger; proving 1.7x to 2.0x slower in zkFOL's setting (checked encoder, combined lane), 1.1x to 2.0x over all variants | Z |

For Zinc+'s showcase, 7 SHA-256 compressions followed by the multi-scalar multiplication part of an
ECDSA verification, the Zinc+ paper reports 40.6 ms to prove, 7.0 ms to verify and 198 KB of proof on
a MacBook Air M4 without zero-knowledge (ePrint 2026/855, abstract). We did not reproduce these
figures.

### 3.6 Limits

These encodings have four limits.

- *Pinned primes.* Route A depends on a projecting prime drawn from the transcript. Pinning it for
  zkFOL statements voids the sum-of-squares conjunction once atom values can reach about √p (Section
  3.1).
- *Range checks in binary_poly columns.* Moving natural numbers to binary_poly columns for their
  range checks alone made proving slower and proofs larger in our measurements (Table 3). binary_poly
  words pay where a statement has bitwise structure (XOR, AND, rotations), which Integer SNARKs
  Figure 1 does not have.
- *Squares inside a clause.* The sum-of-squares conjunction needs these squares, unless selectors,
  CNF or packing take its place (Section 3.4).
- *Packing on Zinc+.* While the program cannot share subexpressions, expanding products multiplies
  its length, so packing gains little on the register recurrence (Table 1) and loses on the doubling
  kernels (Section 3.5).

## 4. Route B: fixed prime fields

This section compiles the logic to a prime field that is fixed in advance, for backends in the style
of Plonky3 or Stwo.

### 4.1 The compilation and its theorem

We compile a judgement (φ, R), with w-bit cells and length l, to an AIR over F_p that we write
A_p^enc(φ, R; w, l), where enc is the encoding chosen for conjunction under a disjunction.

- Cells are committed columns range-checked to w bits, and X is a preprocessed index column.
- A pointer read C_iC_j(X) is a committed column r_ij with the tuple lookup
  (C_j(x), r_ij(x)) ∈ {(y, C_i(y)) : y ∈ [1, l]}, which also discharges Integer SNARKs' pointer
  range checks (Definition 20(2)).
- Atoms are t − t′, and disjunction is a product.
- Conjunction becomes separate constraints at the top level. Under a disjunction it takes the
  challenge form, selectors (φ in DNF), the is-zero bit form, or a norm or packing form with f
  irreducible modulo p.
- reify keeps its Figure 3 value.
- A range check t < C_i becomes C_i − t − 1, bit-decomposed or looked up.

**Cond(p).** We write Cond(p) for the following four conditions. (C1) 2^w ≤ p. (C2) l < p. (C3) For
every atom t = t′ outside reify, p > max(L, U), where [−L, U] is the interval of ⟨t⟩ − ⟨t′⟩ by
interval arithmetic over the syntax tree (reify through its Figure 3 bound). (C4)
p ≥ 2^(w_R) + L_R for each range check whose difference lies in [−L_R, U_R], w_R being the bit
length of U_R. Appendix C.1 gives the intervals and two conditions for other encodings.

**Theorem 6 (soundness and completeness over F_p).** Let (φ, R) be a range-checked judgement in
Integer SNARKs Figure 1 syntax and assume Cond(p).

1. (Completeness) For every interpretation ς with entries in [0, 2^w) and length l, if C ⊨_ς φ; R,
   then A_p^enc(φ, R; w, l) has a satisfying assignment with main columns ς(C) mod p (in the
   challenge form, for every value of the challenges).
2. (Soundness) Every satisfying assignment of A_p^enc(φ, R; w, l) (in the challenge form, with
   V(φ)(x; Λ) = 0 as a polynomial identity) has main columns ς′(C) mod p for a unique w-bounded ς′
   of length l with C ⊨_ς′ φ; R.

*Status.* Argued, with a proof sketch below; each lemma was checked by brute force on small
parameters, and the theorem was checked by computer end to end on four judgements, with w ≤ 4 and
primes below 140 (below 260 for w = 4).

*Proof sketch.* By (C1) each main column lifts uniquely to [0, 2^w). By (C1) and (C2) the lookup
forces in-range pointers and honest reads. Reduction commutes with terms. By (C3) an atom vanishes
modulo p iff it holds over Z, and by (C4) the range checks hold over Z. The encoding is exact on
atom values (Theorem 5, Proposition 2, the challenge identity), and Integer SNARKs Theorem 19 gives
the result. ∎

On the power function, factorial, Fibonacci and a reify example, we found that F_p satisfiability
matched integer validity at every tested prime above the bound, and a decider enumerating every
auxiliary witness agreed on 49,680 cases.

Theorem 6 covers Figure 1 syntax. The UAIR that zkFOL emits adds index pins, limb spellings, slack
rows and plain-mode reads, and each needs the same treatment: the 32-bit natural of version 0.7.0
needs p > 2^33 once guards are counted, and its 64-bit mod comparisons need p > 2^65. The AIR also
range-checks every main cell, which version 0.7.0 does only for natural cells.

*In zkFOL Plus.* The provers over a field apply these conditions to the constraints as they are
emitted. The statement gives the public columns in full and bounds every other one, to a number of
bits or to the whole field. Before it reads a proof, the verifier recomputes from the statement
alone that every factor of every constraint stays strictly between −p and p, by interval arithmetic
over these bounds, and it refuses the statement otherwise (`check` in
`native/zkfol_field/src/bounds.rs`). That is (C3), with a width for each column. For (C1) every cell
is a number below p, for (C2) a trace has at most 2^20 rows, and for (C4) a range check is a bound
on a cell, or an equation with a slack cell that has one. Comparisons take numbers of up to 62 bits
over Goldilocks and Pallas and up to 30 bits over KoalaBear and Mersenne31. We have not written out
the proof of Theorem 6 for the constructs outside Figure 1.

The protocol error is a sum of Schwartz-Zippel terms over a challenge field of about 2^128 elements
(Appendix C.9). LogUp is exact iff N < p, with N the number of looked-up entries in one LogUp
identity, counted with multiplicity over its batched columns (not the table size). In zkFOL Plus the
two verifiers that use LogUp, Plonky3's and Stwo's, check that N < p.

### 4.2 Fields

The following table gives, for each field, p mod 4 and the least non-residue, the largest cell width
w for the power function, both field-native and with Figure 2 verbatim, and the widest limb for 2-,
4- and 8-limb products. We checked its entries, and the statements after it, by computer.

| field | p | p mod 4 (least non-residue) | power function, largest w: field-native | largest w: Figure 2 verbatim | widest limb for 2 / 4 / 8-limb products |
|---|---|---|---:|---:|---|
| Goldilocks | 2^64 − 2^32 + 1 | 1 (7) | 32 | 16 | 31 / 31 / 30 |
| BabyBear | 15·2^27 + 1 | 1 (11) | 15 | 7 | 14 / 14 / 13 |
| KoalaBear | 2^31 − 2^24 + 1 | 1 (3) | 15 | 7 | 14 / 14 / 13 |
| Mersenne31 | 2^31 − 1 | 3 (3) | 15 | 7 | 15 / 14 / 14 |
| secp256k1 base field | 2^256 − 2^32 − 977 | 3 (3) | 128 | 64 | 127 / 127 / 126 |

For p ≡ 3 mod 4 the sum of two squares is anisotropic, so a two-atom Figure 2 conjunction survives
there; three squares never do. Below the bound of (C3), values become range-checked limbs with
carries, and a limb product is exact iff no column sum reaches p. With two 2-bit limbs, for example,
it is unsound for every prime up to 23 and exact at 29.

### 4.3 The power function, compiled

We illustrate the compilation on the power function of Integer SNARKs Appendix D:
φ_pow = (pow2 = 0 ∧ pow3 = 1) ∨ (pow1 = pow1(pow4) ∧ pow2 = pow2(pow4) + 1 ∧
pow3 = pow1·pow3(pow4)), with pow4 a pointer. We commit columns c1, ..., c4 and reads r1, r2, r3
through the lookup (c4, r1, r2, r3) ∈ {(y, c1(y), c2(y), c3(y))}. The encodings then give the
following constraints, which we also checked by computer:

- selectors: s·c2 = 0, s(c3 − 1) = 0, (1 − s)(c1 − r1) = 0, (1 − s)(c2 − r2 − 1) = 0,
  (1 − s)(c3 − c1r3) = 0, which is five constraints of degree 3 and one column;
- challenge form: (c2 + λ(c3 − 1))·((c1 − r1) + λ(c2 − r2 − 1) + λ²(c3 − c1r3)) = 0, one constraint
  of degree 3;
- packing in F_{p^3} with a cubic irreducible modulo p: three constraints of degree 3;
- Integer SNARKs Figure 2: one constraint of degree 6.

Here Cond(p) is 2^w ≤ p, l < p and p > (2^w − 1)², and the lookup discharges the pointer's range
check.

### 4.4 Tightness below the bound

We checked by computer that the bound of (C3) is tight wherever its extreme is attained: the largest
primes accepting false power tables are 7, 47, 223, 953 and 3,967 for w = 2 to 6, just below (2^w −
1)² (at w = 3, 7·7 ≡ 2 mod 47). A search up to twice the bound found no larger one, and none exists
above the bound by the no-wraparound lemma, the step of Theorem 6's proof sketch that uses (C3).

We also checked the following failures by computer. LogUp at N = p accepts p copies of a value
outside the table. With l ≥ p the index column aliases. One challenge shared across AND-levels
accepts ((a ∧ b) ∨ c) ∧ d at (0, 1, 1, p − 1). Finally, zkFOL's forged remainder (Section 2.2)
passes the polynomial and limb checks of version 0.7.0 when they are taken modulo BabyBear or
Mersenne31, but not modulo Goldilocks. With the column bounds of Section 4.1, the verifiers of zkFOL
Plus refuse such remainders over every field they use, KoalaBear and Mersenne31 included.

## 5. Route C: binary fields

This section compiles the logic to binary fields, for backends in the style of Binius.

**Theorem 7 (tower conjunction).** In the Wiedemann tower T_0 = F_2,
T_{i+1} = T_i[X_i]/(X_i² + X_{i−1}X_i + 1) with X_{−1} = 1, and with atom values in T_L, set

$$V(\varphi\wedge\psi)=V(\varphi)+X_h V(\psi)\in T_{h+1},\qquad V(\varphi\vee\psi)=V(\varphi)\cdot V(\psi),$$

where h is the larger level of the two operands, at which the product is also taken. Then
V(φ)(x) = 0 iff x ⊨ φ, with no witness and no randomness.

*Status.* Proof below; also checked by computer on small cases.

*Proof.* {1, X_h} is a basis of T_{h+1} over T_h, and each T_h is a field. ∎

The level rule matters: we checked by computer that using the left operand's generator instead
accepts a ∧ (b ∧ c) at (1, X_0, 1).

In the tower basis a + X_h·b concatenates bit strings, so conjunction is free and disjunction
multiplies in the larger field. A k-way disjunction of m-atom conjunctions, nested evenly, is then m
equations of degree k over T_L, with m rounded up to a power of 2 (CNF needs m^k), and the field
doubles per conjunction nested under a disjunction.
A finite field has no transcendental element to serve as the indeterminate of 2024/954 Remark 6.1.1,
but the tower supplies an algebraic one at every level. A random r ∈ GF(2^128) in its place gives
the random form, with error at most D_Z(φ)/|K| per row, a bound that we checked by computer over
GF(2^8) (Appendix C.10).

Negation takes one inverse witness: ¬φ iff ∃w. 1 + V(φ)·w = 0. It replaces the witness-free
indicator 1 + a^(|K|−1) behind 2024/954 footnote 37. The footnote says degree n; we checked by
computer that for a field of n elements the least degree is n − 1.

**Integer arithmetic** carries the cost of this route. XOR, rotations and equality are linear.
Addition and subtraction modulo 2^W take one committed carry or borrow word. Multiplication is
schoolbook (about W(W − 1) carry bits) or Binius64's IntMul in the exponent of GF(2^128)*, which
needs a parity condition. Ranges [0, 2^W) are free. Arithmetic modulo 2^W is faithful only while
every atom difference stays below 2^W. LogUp is unsound in characteristic 2, where multiplicities
count modulo 2, while grand products with integer exponents remain sound. These statements rest on
the Binius64 Blueprint and on our own computer checks; Appendix C.10 gives the gadgets and
counterexamples.

**Theorem 8 (binary-field compilation BF_W).** Let W satisfy (H_W): |⟨t⟩ − ⟨t′⟩| < 2^W for every
atom (inside reify too), every range-check term in [−2^(W−1), 2^(W−1)), and w < W. For range-checked
(φ, R) and cells in [0, 2^w), the judgement is valid iff BF_W(φ, R) is satisfiable with the cell
words fixed to the cells' binary expansions. In BF_W, terms are W-bit words computed by mod-2^W
gadgets, atoms are pack(t ⊕ t′), conjunction is the tower (or selectors, or the random form),
disjunction is the product, and range checks are signed comparators and borrow chains. The
equivalence is exact in the tower and selector forms; in the random form a false statement passes
for at most a (μ + D_Z(φ))/|K| fraction of the challenges.

*Status.* Argued; checked by computer on the power function.

On the power function we found 0 mismatches over 262,656 exhaustive and 60,000 random tables, and
z3, with every auxiliary word free, agreed on 440 of 440 instances.

**The trade-off.** Characteristic 2 makes the logic cheaper (no squares, free conjunction) and the
integer arithmetic dearer (each + costs W committed bits, and each × costs O(W²) bits or a GKR
exponentiation). Binius64's own guidance prices XOR, NOT, rotations and constants as negligible,
AND, OR and select at one constraint, addition and comparison at one to two, and multiplication at
roughly 4 or 5. On the register recurrence this route costs less to prove than Route A, and more
than Route B with Stwo or Plonky3: at 8,192 rows zkFOL Plus takes 180 ms with Binius64, against
1,634 ms with Zinc+ on the single constraint and 73 to 108 ms with Stwo and Plonky3, all without
privacy. Checking the proof takes 99 ms, against 41 ms with Zinc+. These figures are from the
repository's README, taken on 23 December 2026 on the kind of machine that Appendix A describes; the
2,062.1 ms of Table 1 is version 0.7.0's. We argue that the route pays off most for bitwise
statements such as hashes. Appendix C.6 gives the costs per construct.

*In zkFOL Plus.* The Binius64 prover implements this route with W = 64 and the selector form of
conjunction, on the same split statement as the provers of Route B. The tower and random forms are
not implemented. Its verifier makes the check of Section 4.1 with 2^64 in place of p, which is the
first condition of (H_W) with a width for each column. A range check is again a bound on a cell, or
an equation with a slack cell that has one, so no signed comparator is needed. A product of words
can be 0 modulo 2^64 when neither factor is, so the circuit asks that some factor of each constraint
is 0 (`native/zkfol_binius/src/rules.rs`), and Theorem 5 then applies over the integers. A sum takes
one carry word, a product is schoolbook, and a column of zeros and ones takes one bit a row.
Multisets and pointer reads go through a permutation network in place of grand products.

## 6. Related work

LFKN and Shamir arithmetise over the integers, then reduce modulo a prime too large to wrap (LFKN
take p in (N!, 2N!)) or a random one ("a random prime will do", in Arora and Barak's presentation of
Shamir). Zinc+'s transcript prime is this move. Grädel and Tannen (arXiv:1712.01980, 2017) give the
semiring semantics and the Fundamental Property that we use in Section 2.1; the earlier "Provenance
semirings" (PODS 2007) is by Green, Karvounarakis and Tannen.

Zaratan (ePrint 2024/1548, PKC 2026), Zinc (2025/316, CRYPTO 2025), Zinc+ (2026/855) and Limber
(2026/1635) prove integer relations over a prime chosen after commitment; Limber does so over any
field PCS, small fields included. BitZ (2026/2141) commits the bits of integer coefficients over a
binary field and proves the claims over a random prime field, with range checks "essentially for
free" (abstract). We regard it as the published route closest to integers at binary-field commitment
cost, and it keeps zkFOL's semantics.

Binius (2023/1784), FRI-Binius (2024/504) and the Binius64 Blueprint are the toolkit of Section 5.
Papamanthou, Tamassia and Triandopoulos (CRYPTO 2011) certify set intersection as a gcd by
divisibility and a Bezout identity.

We found no other compositional arithmetisation of full first-order logic into finite-field
constraints, though our searches were limited. The nearest systems handle Datalog (Circuitree) or
SQL (PoneglyphDB, ZKSQL).

**Realising 2024/954 Remark 6.1.1(1).** Both conjunctions that this remark suggests can be realised.

*gcd.* Setting [φ ∧ φ′] = gcd([φ], [φ′]) is exact at every point of every extension (Bezout). We
argue, and have checked by computer, that for P = [φ] and Q = [φ′] a certificate g, u, v, a, b with
P = gu, Q = gv, aP + bQ = g holds exactly for associates of the gcd. It takes five committed
polynomials and three identities at a random point, and we argue that its error is at most
3(deg P + deg Q)/|K|. This is the Papamanthou-Tamassia-Triandopoulos technique.

*Random indeterminates Z, Z′.* This form is exact with one challenge per AND-level (Section 2.3). It
becomes algebraic as the tower generator (Theorem 7) or as packing (Proposition 2), and Zinc+'s
constraint fold supplies it for top-level conjuncts. The complement of 2024/954 footnote 37 becomes
one inverse witness.

## 7. Future work

The results above suggest the following directions. Appendix E collects the details that concern
only zkFOL's implementation.

**The constraint shape at the i64 tier.** In zkFOL Plus the provers over a field take the split with
clause selectors (Section 1.3). At Zinc+'s i64 tier the same shape, with no booleanity, could
replace the single constraint that Zinc+ still takes. With one selector column per branch (Section
3.5), we measured 0.48x to 0.57x of the baseline's prove time on the 1,024- to 8,192-row recurrence
and 0.70x to 0.85x on the 16- and 128-row recurrences, with proofs 4% to 15% larger over the
i64-tier statements of Table 2 (env P). The baseline is version 0.7.0. zkFOL Plus has since cut
Zinc+'s prove time on the longest of these with the single constraint as well (see the repository's
CHANGELOG), so the ratios would have to be measured again. The change that the shape needs in the
bridge to Zinc+ exists as a patch (Appendix A).

**The shape by cell tier.** We favour, provisionally, selectors at the i64 tier and the split alone
at the 768-bit and 7040-bit tiers. Table 2 supports this at the i64 and 7040-bit tiers; at the
768-bit tier, where we have not yet run these shapes, we argue it. The choice awaits measurements
with k − 1 selectors per k-way disjunction and with the presence cell as its own selector (Section
3.5), at the 7040-bit tier again and at the 768-bit tier. We argue that committing 0/1 columns
narrow would remove the wide-tier penalty, but this needs mixed-width int columns.

**Narrow cells.** Width is the largest single lever we measured (Table 3). Reduced forms, used
wherever the meaning allows them, would keep cells narrow, as the doubling rewrite's mod-m kernel
does: it keeps every cell below m.

**Shared subexpressions.** The program zkFOL emits could share subexpressions, through a dup or let
operation or a DAG. We argue that a product of k branches of m atoms would then cost about k·m²
multiplications. Packing would need to be re-measured in that setting, and the selector-packing
hybrid, which we have not timed, measured.

**Protocol booleanity for pointer bits.** Pointer-bit booleanity (Section 3.4(c)) remains to be
re-measured on long traces with composed reads. Appendix E discusses the statement versions that
protocol bit columns need.

**Integrality per statement.** By the argument of Section 3.1, the integrality hypothesis could be
stated per statement: one would find the statements whose Q-models are N-models and range-check the
remaining cells. Which statements these are is open (Section 8, question 1).

**Integer SNARKs, 2024/954 and formal proofs.** Four results could be integrated into the theory of
Integer SNARKs and 2024/954: Theorem 1 (five resources, asymmetry for disjunction); Proposition 2
(packing as the meaning of conjunction, Figure 2 as a norm); Theorem 6, as the F_p counterpart of
Integer SNARKs Corollary 28; and Theorem 8. Theorem 6 is a composition of lemmas proved on paper and
brute-forced on small parameters, so a Lean or Coq proof would replace the arguments that remain.

**Witness generation for long traces.** Longer traces need witness generation beyond its present
limit. AL, zkFOL's witness generator, exceeded its 256M-word heap at 16,000 iterations of the
register recurrence, which caps the traces that zkFOL derives for itself (we did not keep the log of
that run). In zkFOL Plus, Plonky3 and Stwo take longer ones, up to 2^20 rows over Goldilocks
(README, 23 December 2026).

**Backends for Routes B and C.** zkFOL Plus has provers for both routes (Section 1.3). Four things
remain open. First, the theorems of both routes cover Integer SNARKs Figure 1 syntax: the verifiers
check the bounds of zkFOL's extra constructs as well (Section 4.1), and the proofs have still to be
written out for them. Second, it follows from Section 4 that, among the common small fields, only
Goldilocks hosts 32-bit naturals with a field-native encoding. Over KoalaBear and Mersenne31 zkFOL
Plus compares numbers of up to 30 bits, and wider ones need the limbs and carries of Section 4.2.
Third, on these routes the tower conjunction of Theorem 7 and the packed and challenge forms of
Section 2.4 remain to be built and measured against selectors; we measured the packed form only on
Zinc+ (Section 3.5). Fourth, Binius64 has a form that hides the witness, which zkFOL Plus does not
use yet, so its proofs over the binary field are not private.

**Bitwise term formers.** Our measurements and arguments favour binary_poly words only together with
bitwise term formers (XOR, AND, rotations on words), where Zinc+'s SHA-256 gadgets apply. This
direction is subject to the limits of Section 3.6 and to measurement in zkFOL's own commitment
configuration.

## 8. Open questions

1. Which zkFOL statements have only integral rational models, and how cheaply can integrality be
   forced for the rest?
2. Is there a closed form for the least prime admitting an exact degree-1 conjunction on a box (11,
   against 17, the least prime above the Kronecker bound 13, for B = 1 and k = 3)?
3. Can the choice of encoding be treated as an optimisation problem (Integer SNARKs Remark 33),
   using prove time ≈ a + b(d + 2)·ops plus a per-tier column cost?
4. How should reify be treated in field-native encodings? Reifying bits instead of Figure 3 values
   changes its meaning and needs its own soundness statement.
5. How does the univariate route of 2024/954 extend over F_p beyond len ≤ p? On a multiplicative
   subgroup the pointer range check ptr^n = 1 has degree n (log2 n squaring columns bring it to
   degree 2).
6. How does Proposition 3 compare with the Zinc+ paper's own rational-extraction theorem, which we
   were not able to read?
7. How do composed reads on long traces, traces of 2^16 rows and more, and zkFOL statements at the
   768-bit tier perform on Zinc+, and would linear constraints in an (X − a) ideal (equal to "= 0"
   on int cells) reach Zinc+'s MLE-first lane for linear constraints? We have not yet measured any
   of these.
8. Do computer checks confirm Theorems 6 and 8 on a judgement with reify and a range check with a
   negative constant?

---

## Appendix A. Experimental setup and evidence

**Environments.** We ran all timings that carry a tag on one shared KVM guest: Intel Xeon @ 2.30 GHz
(family 6, model 167), 4 vCPUs, one thread per core, AVX-512, 15.7 GiB RAM, Ubuntu 24.04.5, Linux
6.18.44. Other jobs ran at the same time, so absolute times are upper bounds and ratios within one
run are the figures to compare.

| tag | what | software and settings | load (1-minute average) |
|---|---|---|---|
| P | prototype on real zkFOL statements | zkFOL 738a0a3 + `stage2/prototype/prototype.patch`; NIF built by mix compile (rustler 0.38, cargo rustc --release, opt-level 3), rustc 1.91.0, default features (parallel, rayon, 4 threads), simd off; zkFOL's polynomial-commitment code: IPRS over F7340033, inverse rate 8, 100 openings, overflow checks on; Zinc+ ad21f9e, crypto-primitives 9ce6d87; Erlang/OTP 27.3.4.9, Elixir 1.18.4, MIX_ENV=test; 21 interleaved rounds per cell in three runs, 7 in the sweep | 2.41 to 4.00 (medians 2.90 to 3.68) |
| L | NIF crate tests (degree sweep, tiers) | copy of zkFOL's NIF crate, cargo test --release --offline; rustc 1.97.0; Zinc+ ad21f9e, crypto-primitives 9ce6d87; default features (parallel, rayon, 4 threads), no simd; zkFOL's polynomial-commitment code as in P; 1,024 rows × 4 columns; medians of 3 in the degree sweep, two single samples per tier | 4.5 to 6.2 |
| Z | Zinc+ range-check A/B | external crate on Zinc+ 9d28f3f (contains ad21f9e); rustc 1.97.0; -C target-cpu=native; release, LTO off, codegen-units 16; feature simd; one thread; IPRS over F65537 (not zkFOL's F7340033), inverse rate 8, row length 2048, 100 openings, unfolded; transcript-drawn 256-bit prime; 8 values per row, one constraint per value; checked and unchecked encoders, combined and MLE-first lanes (zkFOL's setting: checked, combined); medians of 5 over 2 or 3 runs | 2 to 6 |
| M-bench | column-family costs under Zinc+'s own bench code | external harness on Zinc+ 9d28f3f; rustc 1.97.0 (LLVM 22.1.6); features simd parallel unchecked; -C target-cpu=native; lto true, codegen-units 1; IPRS over F65537, inverse rate 4, 147 openings (commitment alone) or 150 (end to end), flat single-row matrices, overflow checks off; end to end: K witness columns of one family under one trivially true constraint, with the bench's fixed projecting prime; 4 threads, or 1 where marked; min and median of 3 to 5 | 2 to 9 |
| M-zkfol | the same harness under zkFOL's code parameters | build as in M-bench; zkFOL's polynomial-commitment code (IPRS over F7340033, inverse rate 8, 100 openings, overflow checks on, zkFOL's row length); commitment alone (commit, open and verify one column); 4 threads; min and median of 3 to 5 | 2 to 9 |

We ran the checks other than timings on Python 3.11.18 (standard library; z3-solver 5.5.0 and sympy
1.14.0 where noted), at nice 19. The prototype's settings are B = `[]`, S = P1 `[:split]`, S+sel =
P13 `[:split, :selectors]`, S+sel+bits = P123 `[:split, :bits, :selectors]` and S+pack = P1K
`[:split, :packed]`. The statement names are `fib_regs_89`, `fib_doubled_mod_10000`, `regs_mod_1000`
(sweep: `regs_mod_4000`, `regs_mod_8000`), `sudoku_9x9`, `hopped_64` and `fib_doubled_10000`.

**Evidence.** Paths that follow "Zinc+" are in this project's fork of it (Section 1.5) at ad21f9e.
Paths that follow "zkFOL" are in the zkFOL Plus repository at 738a0a3 (version 0.7.0), and paths
that follow "zkFOL Plus" are there at b89b597, unless marked. All other paths are relative to our
working files (scripts, logs and the prototype patch), which are available from the zkFOL Plus
maintainers on request. In the table below, E marks a claim we checked by computation or
measurement, S a claim we read in a source, and A a claim we argue in this paper.

| claim | label | evidence | env |
|---|---|---|---|
| Zinc+ draws q after the commitments; zkFOL pins none | S | Zinc+ `protocol/src/prover.rs:344-411`, `protocol/src/fixed_prime.rs:12-19`; zkFOL `native/zkfol_zinc_plus/src/config.rs:58-67` | |
| challenge order; per-constraint claims; fold | S | `stage2/referee/REPORT.md` ER3 (Zinc+ `piop/src/ideal_check.rs`, `piop/src/combined_poly_resolver.rs:339`, `protocol/src/verifier.rs:521-544`) | |
| prime-divisor bounds 2^−118.5 / 2^−182.9 / 2^−246.5; three squares vanish mod the secp256k1 prime | E | `zincplus-map/scripts/check_projecting_prime.py`, `zincplus-map/logs/check_projecting_prime.log`; `stage2/referee/logs/r5_numbers.log` | |
| rational cells, integral under Word lookups; the extractor's height bound; integer witnesses assumed | S | Zinc+ `README.md:52`, Zinc+ `docs/limber-2026-1635-sound-row.md:36`; Integer SNARKs, the paragraph after Remark 10 and the proof of Lemma 30 | |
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
| zkFOL Plus also states a pointer's bounds a row back | S | zkFOL Plus commit 1fe76b5 (`lib/zkfol/uair/composed.ex`), merged as 42bcecf (pull request #1) | |
| in zkFOL Plus a natural has up to 62 bits, and fewer for Zinc+ from 512 steps on | S, E | zkFOL Plus `lib/zkfol/uair.ex:66-72, 510-513` (commit 4b3ec1a); `a_natural_has_the_bits_of_a_cell` in `lib/examples/e_uair.ex` | |
| zkFOL Plus emits (a) with (b) of Section 3.4 for provers over a field, one selector per branch; Zinc+ takes the single constraint | S, E | zkFOL Plus `lib/zkfol/uair/split.ex:63-88`, `lib/zkfol/uair.ex:859-875`, `lib/zkfol/zinc_plus.ex:94`; `lib/examples/e_split.ex` | |
| the provers of zkFOL Plus for Routes B and C, and their fields | S, E | zkFOL Plus `lib/zkfol/field_prover.ex:70-75`, `native/zkfol_field/src/statement.rs:39-97`; `lib/examples/e_field_prover.ex` | |
| comparisons of up to 62 bits, or 30 over KoalaBear and Mersenne31; traces of at most 2^20 rows; the hiding form of Binius64 is not used | S | zkFOL Plus `lib/zkfol/uair.ex:66-67`, `native/zkfol_field/src/bounds.rs:216-220`, `native/zkfol_field/src/spec.rs:26-28`, `native/zkfol_binius/src/lib.rs:19-20` | |
| before it reads a proof, the verifier recomputes that no factor of a constraint reaches p, or 2^64 on Binius64 | S, E | zkFOL Plus `native/zkfol_field/src/bounds.rs:68-101`, called at `native/zkfol_field/src/statement.rs:204`; `bounds_that_let_a_constraint_wrap_are_refused_with_a_valid_proof` in `native/zkfol_plonky3/src/tests.rs` | |
| the Plonky3 and Stwo verifiers check N < p for LogUp | S | Plonky3 `batch-stark/src/verifier/mod.rs:605` at 0d80373; zkFOL Plus `native/zkfol_stwo/src/security.rs:66-72` | |
| the verifiers of zkFOL Plus refuse forged remainders over every field | E | zkFOL Plus `native/zkfol_field/tests/support/fixtures/forged`; `the_verifier_refuses_every_forged_trace` in each prover's `src/tests.rs` | |
| the Binius64 circuit: selectors, sums modulo 2^64, some factor of each constraint 0, a permutation network | S, E | zkFOL Plus `native/zkfol_binius/src/rules.rs`, `circuit.rs`, `network.rs` and `tests.rs` | |
| times of zkFOL Plus's provers on the 8,192-row recurrence; the longest traces; Zinc+'s shorter prove time on the single constraint | E | zkFOL Plus `README.org` and `CHANGELOG.org`, 23 December 2026 | |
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

We verified the entries below against primary records (`stage2/bib/REPORT.md` in our working files),
except the one marked partly verified and the provers of zkFOL Plus, which are as its crates pin
them.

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
- The provers of zkFOL Plus, as its crates pin them (`native/*/Cargo.toml`): Plonky3 at 0d80373;
  Stwo, https://github.com/starkware-libs/proving at commit 27d1eff (2026-12-20); halo2,
  https://github.com/zcash/halo2 as halo2_proofs 0.4.2; Binius64,
  https://github.com/binius-zk/binius64 at commit 487127b (2026-11-20).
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

**C.1 Cond(p)** (Route B). Theorem 6 assumes (C1) to (C4); (C5) and (C6) are for other encodings.

- (C1) 2^w ≤ p.
- (C2) l < p.
- (C3) p > max(L, U) for every atom outside reify, where [−L, U] is the interval of ⟨t⟩ − ⟨t′⟩ given
  by I(q) = [q, q] for a constant q, I(cell) = I(read) = [0, 2^w − 1], I(X) = [1, l],
  I(len) = [l, l], endpoint sums for +, the extreme endpoint products for ×, and
  I(reify φ) = [0, B(φ)], with B(t = t′) the largest square on I(t − t′), B(φ ∧ ψ) = B(φ) + B(ψ) and
  B(φ ∨ ψ) = B(φ)·B(ψ).
- (C4) p ≥ 2^(w_R) + L_R for each range check, where [−L_R, U_R] is the interval of its difference and
  w_R is the number of bits into which that difference is decomposed. The check is complete iff
  U_R < 2^(w_R). We use the bit length of U_R, which is the least such w_R.
- (C5) For Figure 2 verbatim, p exceeds the sum of the Figure 3 bounds of the conjuncts of every
  AND-chain outside reify.
- (C6) For bits summed as in Integer SNARKs' Slogan 2, p exceeds the length of every AND-chain: a sum
  of n falsity bits is zero iff all of them are, exactly when n < p.

**C.2 (H_W)** (Route C). Theorem 8 assumes that |⟨t⟩ − ⟨t′⟩| < 2^W for every atom, including atoms
inside reify, that every range-check term lies in [−2^(W−1), 2^(W−1)), and that w < W. Interval
arithmetic gives one W for all interpretations at once.

**C.3 Faithfulness conditions.** We checked the conditions in this paragraph by computer. Bit
decomposition is a range check iff 2^w ≤ p (it is void if 2^w > p). The vanishing product
Π_{j≤B}(v − j) is a range check iff B < p. The tuple lookup forces honest reads and in-range pointers
iff l < p and 2^w ≤ p (with the table restricted to active rows), and compressing a tuple by a + βb
errs for at most |T| values of β. A bit-indexed multilinear read needs Boolean address bits, since one
non-Boolean bit reaches any target value. LogUp needs N < p, as in Section 4.1; in characteristic 2 we
use grand products instead. For Zinc+'s booleanity over rational cells, if |a|, |b| ≤ H and
a/b ∈ {0, 1} modulo q, then a/b ∈ {0, 1} once q > 2H, and this bound is tight.

**C.4 Tightness of the power function's bound.** For each cell width w we give the largest prime at
which the field-native encodings accept a false table. We searched by computer up to twice the bound;
above the bound there is no such prime, by the no-wraparound lemma.

| w | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| bound (2^w − 1)² | 9 | 49 | 225 | 961 | 3,969 |
| largest false-acceptance prime | 7 | 47 | 223 | 953 | 3,967 |

**C.5 Route B cost per construct.** We argue that the constructs of Route B cost as follows.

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

**C.6 Route C cost per construct** (W-bit words, per row). We argue that the constructs of Route C
cost as follows.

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

**C.7 Binary polynomials in Z[X].** We checked by computer that a product of d cells of 32 bits has
X-degree at most 31d and largest coefficient 32, 768, 21,856, 628,160 and 18,463,136 for d = 2 to 6,
and that one Z[X] product carries the integer product at X = 2 and the carry-less product modulo 2.
Zinc+'s projecting prime has 128, 192 (above 100-bit security) or 256 bits; zkFOL uses 256.

**C.8 The SK example.** The SK reduction of Integer SNARKs Appendix D has five disjuncts of 1, 2, 1, 4
and 5 atoms, with clause degrees 4, 8, 1, 2 and 1. Figure 2 is one constraint of degree 32; CNF is 40
constraints of degree 16; the challenge identity is 9 constraints of degree 16; packing is 5
constraints of degree 16 with no column; selectors are 13 constraints of degree 9 with 4 columns; and
the best two-group hybrid ({Kred, Id, Par, Tran} packed, {Sred} alone) is 7 constraints of degree 9
with one column. We take the degrees from the calculus of Section 2.4: twice the sum of the clause
degrees for Figure 2, the sum for packing, and one more than the maximum for selectors. The calculus
matched every polynomial that we expanded by computer; the SK polynomial itself was too large to
expand.

**C.9 Protocol error of Route B.** Let K be the challenge field (|K| ≥ 2^λ, an extension field for
31-bit primes), m the number of constraints, μ = ⌈log2 l⌉, d the largest constraint degree and n_ptr
the number of pointer rows. We argue that the protocol error satisfies

$$\varepsilon\le\frac{D_Z(\varphi)}{|K|}+\frac{m-1}{|K|}+\frac{\mu}{|K|}+\frac{\mu(d+1)}{|K|}+\sum\varepsilon_{\mathrm{LogUp}}+\frac{n_{\mathrm{ptr}} l}{|K|}+\varepsilon_{\mathrm{PCS}},$$

where D_Z(φ) is the total degree of the predicate in the conjunction challenges (0 for the selector,
bit and norm forms) and ε_LogUp ≤ 2(N + |T|)/|K| + ε_GKR per instance, valid only when N < p. Here N
is as in Section 4.1, and the equivalence stated there (LogUp is exact iff N < p) ranges over all
witnesses and assumes that the table is not all of F_p. In 31-bit fields one instance must stay below
about 2^31 looked-up entries, so 2^26 rows of 32 batched columns already need splitting.

D_Z depends on how the challenges are allocated. One challenge per AND-level, used as powers, gives
the power function D_Z = 3, and the false-acceptance fraction reaches 3/p; a fresh linear challenge
per binary AND node gives D_Z = 2. Sharing one challenge across AND-levels is unsound. Challenges must
be drawn after every column they constrain is committed, and Booleanising a value that depends on a
challenge needs a second commitment round. We checked the conjunction term by computer on the power
function (l = 2, w = 2, D_Z = 2): the worst exact acceptance is 0.1736 at p = 11, against
D_Z/p = 0.1818.

**C.10 Characteristic-2 gadgets and counterexamples.** We take the cited gadgets from their sources,
and we checked the gadgets and the counterexamples by computer at the sizes given, IntMul only in
its scaled-down form.

- *Addition modulo 2^W* (Binius64 Blueprint, Appendix A, p. 55). The prover commits a carry word
  c_out, c_in is c_out shifted left by one, and the constraints are
  (x ⊕ c_in) ∧ (y ⊕ c_in) = c_in ⊕ c_out and z = x ⊕ y ⊕ c_in. Bitwise they say
  c_i = maj(x_i, y_i, c_(i−1)), so the carry word is unique, which we checked for all pairs at W = 8.
  Subtraction puts ¬x in place of x, and comparison reads the final borrow.
- *Multiplication.* The schoolbook method uses W − 1 adders, whose carries are unique (checked
  exhaustively at W = 4), with about 992 carry bits at W = 32 and 4,032 at W = 64. The alternative
  is Binius64's IntMul, which checks a·b = 2^64·hi + lo as (g^a)^b = (g^(2^64))^hi·g^lo in
  GF(2^128)*, valid modulo the group order 2^128 − 1, together with the parity condition a·b ≡ lo
  (mod 2) for the one residue that the group cannot see (Blueprint pp. 20 to 21). Scaled down, the
  identity alone admits a spurious (hi, lo) for 31 operand pairs in GF(2^8) with 4-bit words and for
  511 in GF(2^16) with 8-bit words, all with a·b = 0 and hi = lo = all ones; the parity condition
  removes them.
- *Faithful wraparound.* A term computed by mod-2^W gadgets equals ⟨t⟩ mod 2^W, and an atom is
  faithful iff |⟨t⟩ − ⟨t′⟩| < 2^W. Without the bound a mod-8 power function accepts 11,870 of the
  35,080 invalid tables among 60,000 random tables (6·6 = 36 is stored as 4).
- *LogUp.* Over GF(2^8) with table {0, ..., 15}, the lookups (200, 200) with multiplicity 0 satisfy
  the identity for all 239 admissible challenges, since multiplicities count modulo 2. The grand
  product Π_i(α + a_i) = Π_t(α + T_t)^(m_t) with integer exponents is sound in every characteristic
  (error at most max(n, Σ_t m_t)/|K|), and so is Plookup.
- *Random conjunction.* For (e_1 ∧ e_2) ∨ (e_3 ∧ e_4) over GF(2^8) the bound is 2/256. With two
  challenges the worst false-acceptance fraction is 511/65,536 = 0.00780; with one challenge it is
  exactly 2/256, so the bound is tight.
- *The power function, per row.* It takes 4w cell bits, three read words, w carry bits for the
  successor, a full-width product (about 2w(w − 1) carry bits, 1,984 at w = 32, or one IntMul), five
  atoms as XORs, one equation over T_8 (four of degree 2 over T_6), and one inverse and one borrow
  chain for the pointer bounds. Conjunction as XOR in a single field accepts 16 (l = 1), 2,226 (l = 2)
  and 2,666 (random) invalid power tables; BF_W accepts none.

## Appendix D. Glossary

This appendix explains the Zinc+ and zkFOL terms used in the paper.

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
  the commitments, so the prover cannot choose it; a *fixed* projecting prime is an option that
  Section 3.1 rules out for zkFOL.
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
- **Limb spelling**: a natural written as limbs under Word lookups, plus the constraint that
  recombines them. In version 0.7.0 a natural is 0 ≤ t < 2^32, in four 8-bit limbs. In zkFOL Plus
  it has up to 62 bits, and its limbs for Zinc+ have 8 to 13 bits (Section 3.3).
- **Index pins**: the backend has no row index, so X is a committed column beside a column of ones,
  held in place by four constraints (degree 4 once squared and summed into the Figure 2 polynomial).
- **Plain and Composed reads**: a UAIR with no pointer read is Plain, its reads being shifts, ties
  to fixed cells, or reads aimed at an address and spelled with committed columns; a UAIR with
  pointer reads C_iC_j(X) is Composed, and hands them to Zinc+'s pointer query, with address bits
  kept Boolean by (b² − b)² inside the polynomial (in zkFOL Plus also a row back; Section 3.3).
- **GT and the GT face**: Glamorous Toolkit, the live environment that displays zkFOL's statements;
  the face (zkFOL `lib/zkfol/face.ex`) shapes a statement's rows for those views.

## Appendix E. Implementation notes for zkFOL

These notes concern the implementation of the constraint shape of Section 3.4. zkFOL Plus emits (a)
with (b) as `Zkfol.Uair.Split`, when `Zkfol.Uair.emit/5` is asked for `:split`, and its four provers
over a field take it: Plonky3, Stwo, halo2 and Binius64. Zinc+ takes the single constraint.

**Wire format and verifiers.** The split with clause selectors needed no change to the statement
bytes (`ZKFS`, version 2), in which a program may leave several roots, each a constraint. For a
prover over a field those bytes are wrapped in a second format (`ZKFP`, version 1), which adds the
prover, the field, the security level, whether the proof is private, and a bound for each column
(`native/zkfol_field/src/statement.rs`). The bridge to Zinc+ still refuses a program that leaves
more than one root (`native/zkfol_zinc_plus/src/runtime.rs:235-237`). There the split needs
verifiers that run the multi-root interpreter, and every statement would get new bytes and with
them a new digest.

**Examples and views.** It would be better for examples that assert exact shapes (degree 4, 107 ops,
6 and 11 columns) to assert relations. The Glamorous Toolkit (GT) face shows the selector rows as s1,
s2 and so on.

**Statement versions.** For Zinc+ a statement-version policy is an open design decision, and it has
to be settled before protocol bit columns are carried. The prototype's version 3 is a sketch. For a
prover over a field, a bound of one bit already marks a Boolean column, and the verifier holds it to
0 or 1 on every row.
