//! Bytes nobody meant as a statement or a proof: refused, quickly, and in little memory.

use zkfol_binius::{prove, verify};
use zkfol_field::Prover;

#[path = "../../zkfol_field/tests/support/hostile.rs"]
mod hostile;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;

#[test]
fn hostile_bytes_are_refused_quickly_and_in_little_memory() {
    hostile::refused_quickly_and_in_little_memory(hostile::Asked {
        prover: Prover::Binius,
        prove,
        verify,
        honest: "regs_mod_1000",
        changes: 500,
        room: 64 << 20,
        wide: &[(300, false)],
    });
}
