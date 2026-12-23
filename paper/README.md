# The papers behind zkFOL Plus

This folder holds two papers: the technical paper of zkFOL Plus, which takes first-order logic to
prime and binary fields, and the paper that zkFOL and zkFOL Plus build on.

## zkFOL Plus - Arithmetising First-Order Logic over Prime and Binary Fields

- [`zkfol-plus-prime-and-binary-fields.pdf`](zkfol-plus-prime-and-binary-fields.pdf): the paper.
- [`../analysis/FINITE_FIELDS.md`](../analysis/FINITE_FIELDS.md): the same text as a web page.

Most fast proof systems compute in a finite field, where a sum of squares can be 0 without each of
its terms being 0. The paper shows what the logic needs from a field, and how it keeps its exact
meaning over prime fields and over binary fields.

## Integer SNARKs for First-Order Logic

By Murdoch J. Gabbay and Andrew Mendelsohn. The files are as the authors published them:

- [`fol-zinc.pdf`](fol-zinc.pdf): the paper, in the draft its authors compiled for the zkFOL
  repository on 29 September 2026. Its authors license it under CC BY 4.0.
- [`fol-zinc.pdf.sha256`](fol-zinc.pdf.sha256): the SHA-256 checksum of the PDF. To check your copy,
  run `sha256sum -c fol-zinc.pdf.sha256` in this folder.
- [`fol-zinc-text-extracted.md`](fol-zinc-text-extracted.md): the text of the PDF, for quick search.
  The PDF is the version to cite.

The paper turns statements of first-order logic into arithmetic over the integers, so that a
statement is true exactly when its value is 0. An equation becomes the square of a difference, "and"
becomes a sum and "or" becomes a product, and the paper proves this translation sound and complete.
It then writes a statement as polynomial constraints and range checks in the form that the proof
system Zinc takes, which gives a SNARK for first-order logic over the integers.

## What zkFOL Plus adds

zkFOL implements the logic of *Integer SNARKs for First-Order Logic* and proves it over whole numbers
with Zinc+, the successor of Zinc. zkFOL Plus keeps that prover and goes further:

- **Prime and binary fields.** The same logic also proves over a finite field: a prime field with
  Plonky3, which is the default, or with Stwo or halo2, and a binary field with Binius64.
- **A second constraint shape.** For Zinc+ a rule becomes one polynomial. For a field it becomes one
  constraint for each part joined by "and", with a selector for each branch of an "or". Section 3.4
  of the zkFOL Plus paper describes it.
- **Private proofs.** Plonky3 and halo2 can hide the numbers in the witness.
- **Contracts.** A rule can govern how a coin is spent. Statements have a fixed byte format and a
  verifier of their own, so a node can check each proof by itself.

[The backend study](../analysis/BACKENDS.md) measures Zinc+, Plonky3, Stwo and halo2 on real zkFOL
statements. The [main README](../README.org) shows how to use each prover and what it can carry.

zkFOL Plus is independent work. The authors of *Integer SNARKs for First-Order Logic* have not
reviewed or endorsed it.
