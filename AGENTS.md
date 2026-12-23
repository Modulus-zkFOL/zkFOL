# zkFOL Plus

zkFOL Plus builds on zkFOL, the Elixir compiler for the logic of *Integer SNARKs for First-Order
Logic* (Gabbay and Mendelsohn, in `paper/`). It arithmetises a statement to a uniform AIR and
proves it over a field through Plonky3, Stwo, halo2 or Binius64, or over the integers through
Zinc+. A single Elixir application drives every prover **in-process via Rustler NIFs** (not an
external runner).

## Conventions (source of truth — read them)

The project's coding and git conventions live as skills in `.claude/skills/`. Read
them; do not rely on paraphrase (they evolve):

- `general-conventions/SKILL.md` — language-agnostic: minimize code, generalize
  don't special-case, dead code is noise, typed cross-module structures, **run
  examples before reviewing**, the anti-patterns (never add scope / single-use
  abstractions / handle impossible errors), the failure protocol.
- `elixir-conventions/SKILL.md` — pattern-match in heads, `with` over nested `case`,
  never nest reduces, map-then-combine over stateful reduce, `typedstruct`, ExExample.
- `git-conventions/SKILL.md` — the topic-branch DAG (base/next/main/maint, one concern
  per topic, base-on/merge, no evil merges, fold fixes to origin).
- `code-review/SKILL.md` — invoked on demand for reviews.

## Build / test / run

- `mix compile`: compiles Elixir + the Rust NIFs (`native/zkfol_zinc_plus` and
  `native/zkfol_plonky3`, rustler, each on the toolchain its crate pins). `native/zkfol_stwo`,
  `native/zkfol_halo2` and `native/zkfol_binius` build where
  `config :zkfol, stwo: true, halo2: true, binius: true` asks, as the test environment does.
  The NIF builds are slow; avoid needless recompiles.
- `mix test` — runs the examples as tests (`test/examples_test.exs` wires each
  `Examples.E<Module>` in via `use ExExample.ExUnit`).
- `mix dialyzer` — type check.
- `mix format` — 98-char lines; run before finalizing.
- One-off: `MIX_ENV=test timeout 60 mix run -e 'Examples.EFacts.refusals()'` (never `--no-halt`;
  dev's mnesia store belongs to the live GT node). The test env lands every solve on one shared AL
  branch, so the suite is quick once the provers are built. Run it freely.
- Examples live in `lib/examples/e_<module>.ex`, module `E<Module>`. They are the
  primary verification — **run them, don't reason from signatures**.

## The pipeline (what compiles a statement to a proof)

A `Zkfol.Statement` flows through a `Zkfol.Pipeline` of passes (each `{module, opts}`), its stage
a sum type: `:raw`, then a `Zkfol.Derivation`, then a `Zkfol.Statement.Solved`. Only proving needs
the lowering to Φ, which is why it runs last. `Zkfol.eval/3` finds answers on AL alone, without
the pipeline. The modules:

- `Zkfol.Lang` — the relational surface: separate `defrel` clauses generate module
  constructors; `rel do ... end` constructs a relation directly. Calls use Elixir
  references, passed relations use `r()`, and head parameters can be called as `r(x)`. `use Zkfol`
  imports the syntax and standard library; `use Zkfol.Lang` imports only the syntax.
- `Zkfol.Program` collects referenced definitions and identifies recursive members.
  `Zkfol.Phi` is the last pass: it lowers relations and lays the derivation on their
  allocation, reaching `Solved`.
- `Zkfol.Al`: the AL backend. It runs the statement as clauses, and the derivation IS the witness
  (judged by the oracle). `install/3` and `invoke/3` load the clauses and call them, and
  `derived/3` runs them with tracing and returns the derivation, which `Zkfol.Phi.relaid/2` lays
  out as the witness. Refusals are typed (`no_answer` is a finite no, `unresolved_within_budget`
  outran AL's reduction budget) and nothing searches by witness size. `Zkfol.Unfold` replaces a
  call by its clause where it can. The relations left share one trace, and each has a presence row
  that is 1 in the columns where its facts stand. Surface guards (`x > 2`) steer the derivation
  and compile into the predicate as slack. `Zkfol.Facts` reads order-2 descriptors;
  `Zkfol.Doubling` rewrites recurrences to a log-depth kernel.
- `Zkfol.Witness` — runs the statement via `Al.derived`; the derivation is the answer.
- `Zkfol.Uair`: `emit/5` translates a Solved statement to constraints over committed columns, in
  one of two shapes: `:summed`, the one polynomial of Figure 2, which Zinc+ proves, or `:split`,
  one constraint per conjunct with a selector per branch (`Uair.Split`), which a prover over a
  field takes. `Zkfol.Prover` picks the shape for the prover asked for, Plonky3 unless told
  otherwise. Mode is a sum: `Uair.Plain | Composed`
  (`Composed` = Section 4 lowering for unscheduled pointers; its reads prove
  natively on Zinc+'s pointer query).
- `Zkfol.FieldProver`: the provers over a field, for `prover: :plonky3`, `:stwo`, `:halo2`
  or `:binius`. They take the split shape (`Uair.emit/5`), answer their caller with statement and
  proof bytes, and verify from those alone. Each has a crate, `native/zkfol_<prover>`, and
  `native/zkfol_field` holds what they share: the statement, its bounds and its rules.
- `Zkfol.Contract`: a rule that reads the transaction spending it. `build/3` gives the commitment
  a box carries, with the rule, the descriptor of its facts (`Zkfol.Context`) and the proof.
  `Zkfol.Spend` does the same for a plain statement, and `Zkfol.Uair.Wire` writes the statement
  bytes that a box commits to.
- `Zkfol`: the front door, `compile/2` / `emit/2`, journalling the whole act, and
  `verify/2` for a field prover's bytes.

Cross-cutting: `Zkfol.Ast` (the algebra, Figure 2), `Zkfol.Refusal` (typed refusals:
`{reason, detail}`, never string errors), `Zkfol.Log` (the session's command log, an append-only
mnesia table in RAM; `application.ex` runs `Log.setup` + the `Prover`),
`Zkfol.Interpretation`/`Semantics` (the witness oracle: an interpretation is Definition 16's
matrix over N, `eval` is Figure 3 with `:error` for the undefined cell, `valid?/2` the judgement),
`Zkfol.ZincPlus` (Zinc+'s NIF boundary). Machinery ships only with a producer: the BitPoly
`Lookup` mode and `Zkfol.Range` were removed until an emitter exists; their return paths are
documented.

`src/` is a **Glamorous Toolkit** Tonel package (live views over a uair, the pipeline as
a graph) that reads the running node over `gt_bridge` — independent of `lib/`.

## Git workflow

The rules live in the git-conventions skill: read it, don't paraphrase it. This repository has no
`base` or `next` branch. Topics start from `main`, hold one concern each, and enter `main` by
merge.

## Project-specific notes

- Zinc+ is a cargo git dep on the `Modulus-zkFOL/zinc-plus` fork. The trace column wall depends
  on the pinned `PnttConfig`; read `native/zkfol_zinc_plus/src/config.rs` for the current
  limit rather than quoting a number (it moves with the pin).
- `src/` (Glamorous Toolkit) and `lib/` diverge in both directions — some GT work is done in
  the image, some on disk. Never export the image wholesale over the worktree; splice per file.
