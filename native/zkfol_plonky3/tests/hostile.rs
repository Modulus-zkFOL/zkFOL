//! Bytes nobody meant as a statement or a proof: refused, quickly, and in little memory.

use zkfol_field::Prover;
use zkfol_plonky3::{prove, verify};

#[path = "../../zkfol_field/tests/support/hostile.rs"]
mod hostile;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;

#[test]
fn hostile_bytes_are_refused_quickly_and_in_little_memory() {
    hostile::refused_quickly_and_in_little_memory(hostile::Asked {
        prover: Prover::Plonky3,
        prove,
        verify,
        honest: "regs_mod_1000",
        changes: 2000,
        room: 8 << 20,
        wide: &[(600, false), (300, true)],
    });
}
