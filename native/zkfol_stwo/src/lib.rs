//! zkFOL statements proved on Stwo, over the field of `2^31 - 1`.
//!
//! [`prove`] takes the compiler's statement, the `ZKFS` bytes of `Zkfol.Uair.Wire`, and its
//! witness. It returns the statement a verifier needs, the `ZKFP` bytes of `zkfol_field`,
//! and a proof. [`verify`] takes those two and nothing else.
//!
//! What a proof that verifies establishes is what it does on every prover over a field: there
//! is a trace of whole numbers that keeps every rule of the compiler's statement over the
//! integers, with the public columns the statement gives.
//!
//! Stwo has no way to hide a witness, so a private proof is refused.
//!
//! # Limits
//!
//! The field is small. A number of more than 31 bits is refused, and so is a comparison from
//! 2^30 on, or any other constraint that could reach the modulus.
//!
//! The challenges are from a field of 2^124 elements, which leaves less room for security the
//! longer and the wider a trace is. At 100 bits one of 2^16 rows can commit about sixty
//! columns, and one of 2^14 a hundred and fifty. [`Refusal::SecurityOutOfReach`] says when a
//! trace has too many, and [`Refusal::TooLarge`] when it is past what the shared crate takes.

use zkfol_field::trace::columns;
use zkfol_field::{caught, stated, Proved, Prover, Statement};
pub use zkfol_field::{Field, Options, Refusal};

use crate::stark::Stark;

mod air;
mod nif;
mod security;
mod stark;
#[cfg(test)]
mod tests;

/// Prove that a trace with `spec`'s public columns and these `witness` columns, the ones
/// after them in order, keeps the rules of `spec`, and return the statement and the proof.
///
/// A witness that breaks a rule is refused by the rule, and a statement that cannot be
/// proved in the field, or not at the security asked for, is refused before any proving.
pub fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved {
    caught(|| {
        let (bytes, statement, cells) = stated(Prover::Stwo, spec, witness, options)?;
        let stark = Stark::new(&statement)?;
        let proof = stark.prove(&stark.trace(&columns(&stark.layout, &cells)))?;
        Ok((bytes, proof))
    })
}

/// Accept `proof` if it establishes `statement`, and otherwise say why not.
pub fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
    caught(|| Stark::new(&Statement::read_for(Prover::Stwo, statement)?)?.verify(proof))
}
