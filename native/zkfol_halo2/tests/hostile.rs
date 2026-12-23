//! Bytes nobody meant as a statement or a proof: refused, quickly, and in little memory.

use zkfol_field::Prover;
use zkfol_halo2::{prove, verify};

#[path = "../../zkfol_field/tests/support/hostile.rs"]
mod hostile;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;

#[test]
fn hostile_bytes_are_refused_quickly_and_in_little_memory() {
    hostile::refused_quickly_and_in_little_memory(hostile::Asked {
        prover: Prover::Halo2,
        prove,
        verify,
        honest: "bounds_42",
        changes: 40,
        room: 96 << 20,
        wide: &[(60, false), (60, true)],
    });
}
