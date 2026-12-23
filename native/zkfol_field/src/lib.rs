//! What every field prover of zkFOL shares: the statement, its bounds, its meaning.
//!
//! zkFOL compiles a judgement to polynomial constraints over the integers. A field prover
//! checks them modulo a prime `p`, or on a binary field modulo `2^64`, the words it proves
//! over. That keeps the integer meaning only while every cell is bounded and no constraint can
//! wrap around `p` (Cond(p) and Theorem 6 of `analysis/FINITE_FIELDS.md`). So a field prover's statement is the compiler's statement
//! plus one bound per column, and its verifier recomputes from those two alone that nothing
//! can wrap before it looks at a proof.
//!
//! - [`Spec`] reads the compiler's statement, the `ZKFS` bytes of `Zkfol.Uair.Wire`.
//! - [`Statement`] reads and writes the `ZKFP` bytes a field proof is checked against.
//!   Reading one checks its bounds, so a [`Statement`] that was read cannot wrap.
//! - [`bounds`] holds that check, and the planner that picks a prover's bounds.
//! - [`witness`] is the reference checker: the statement's rules over the integers.
//! - [`layout`] and [`trace`] lay a statement and its witness out on one trace, and [`rules`]
//!   states what holds of it, for the proof systems that have rows and lookups.
//! - [`stated`], [`limited`] and [`caught`] are what a prover crate does before its proof
//!   system runs, and around it.
//! - [`Refusal`] is every way any of it can say no.
//!
//! A prover crate built on this one exposes two functions over bytes:
//! `prove(spec, witness, options) -> (statement, proof)` and `verify(statement, proof)`.

pub mod bounds;
mod call;
pub mod layout;
#[cfg(feature = "nif")]
pub mod nif;
mod reader;
mod refusal;
pub mod rules;
mod spec;
mod statement;
pub mod trace;
pub mod witness;

pub use bounds::Bound;
pub use call::{caught, limited, stated, Proved};
pub use refusal::{Refusal, Rule};
pub use spec::{eval, Cell, Lookup, Op, Permuted, Program, Read, Selected, Shift, Spec, Tie};
pub use statement::{Field, Options, Prover, Statement, LEAST_SECURITY};
