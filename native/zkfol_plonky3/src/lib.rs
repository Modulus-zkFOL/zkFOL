//! zkFOL statements proved on Plonky3, over Goldilocks or KoalaBear.
//!
//! [`prove`] takes the compiler's statement, the `ZKFS` bytes of `Zkfol.Uair.Wire`, and its
//! witness. It returns the statement a verifier needs, the `ZKFP` bytes of `zkfol_field`,
//! and a proof. [`verify`] takes those two and nothing else.
//!
//! What a proof that verifies establishes, up to the statement's security: there is a trace
//! of whole numbers, from 0 to below the field's modulus, that keeps every rule of the
//! compiler's statement over the integers, with the public columns the statement gives. The
//! verifier recomputes from the statement that no constraint can wrap around the modulus,
//! derives the trace's height and the proof's parameters from it, and binds all of its bytes
//! into the transcript. None of that is taken from the prover's word.
//!
//! # Privacy
//!
//! A statement is public, private proof or not. It is the compiler's statement, with the
//! trace's length and the public columns, and the bounds. A proof without
//! [`Options::private`] opens cells of the trace's encoding and claims no privacy at all.
//!
//! With it, the bounds follow from the rest of the statement and add nothing to it. Every
//! committed column is blinded and salted by Plonky3's hiding commitments, on a trace long
//! enough for all that a proof opens. And every lookup stays inside one AIR, so the total a
//! proof publishes for them is zero for every witness. That is meant to be statistical zero
//! knowledge. It is argued from those parts, and no proof of it for the whole has been
//! written.
//!
//! # Limits
//!
//! [`prove`] takes cells of an `i64` from 0 up, and below the modulus on KoalaBear. A trace
//! has at most 2^20 rows, and [`Refusal::SecurityOutOfReach`] says when it is too long for
//! the security asked for. [`Refusal::TooLarge`] says when a statement takes more to check
//! than a verifier gives it: over 2^14 committed columns, over 2^12 lookup messages on a row,
//! or over 2^24 cells of columns the verifier computes itself, such as one for each public
//! column and tied row.
//!
//! Neither function panics. A panic below them is caught and comes back as a
//! [`Refusal::Stopped`]. Each call runs on a stack of its own, so it asks little of the
//! caller's.

use std::{io, thread};

use rand::rngs::{StdRng, SysRng};
use rand::SeedableRng;
use zkfol_field::{bounds, witness, Prover, Spec, Statement};
pub use zkfol_field::{Field, Options, Refusal};

use crate::config::{goldilocks, koala_bear};
use crate::stark::Stark;

mod air;
mod config;
mod layout;
mod nif;
mod security;
mod stark;
#[cfg(test)]
mod tests;
mod trace;

/// Run `$body` with `$suite` the suite that `$options` ask for.
macro_rules! with_suite {
    ($options:expr, $suite:ident => $body:expr) => {
        match ($options.field, $options.private) {
            (Field::Goldilocks, false) => {
                type $suite = goldilocks::Plain;
                $body
            }
            (Field::Goldilocks, true) => {
                type $suite = goldilocks::Hiding;
                $body
            }
            (Field::KoalaBear, false) => {
                type $suite = koala_bear::Plain;
                $body
            }
            (Field::KoalaBear, true) => {
                type $suite = koala_bear::Hiding;
                $body
            }
        }
    };
}
#[cfg(test)]
use with_suite;

/// Prove that a trace with `spec`'s public columns and these `witness` columns, the ones
/// after them in order, keeps the rules of `spec`, and return the statement and the proof.
///
/// A witness that breaks a rule is refused by the rule, and a statement that cannot be
/// proved in the field, or not at the security asked for, is refused before any proving.
pub fn prove(
    spec: &[u8],
    witness: &[Vec<i64>],
    options: &Options,
) -> Result<(Vec<u8>, Vec<u8>), Refusal> {
    caught(|| {
        let read = Spec::read(spec)?;
        let cells = [&read.public, witness].concat();
        witness::check(&read, &cells)?;
        let bounds = bounds::plan(&read, witness, options)?;
        let bytes = Statement::write(Prover::Plonky3, options, &bounds, spec);
        // What is proved is what a verifier will read.
        let statement = Statement::read(&bytes)?;
        // What blinds a proof comes from the system, for each proof anew.
        let rng = StdRng::try_from_rng(&mut SysRng)
            .map_err(|error| Refusal::Stopped { said: error.to_string() })?;
        let proof = with_suite!(options, S => {
            let stark = Stark::<S>::new(&statement, rng)?;
            stark.prove(&trace::columns(&stark.layout, &cells))
        })?;
        Ok((bytes, proof))
    })
}

/// Accept `proof` if it establishes `statement`, and otherwise say why not.
///
/// What is established is the statement in these bytes, so a caller holds them to the one it
/// has in mind: their digest, or the `ZKFS` bytes they end in.
pub fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
    caught(|| {
        let statement = Statement::read(statement)?;
        // The one prover there is. Another makes this a choice, and this line an error.
        let Prover::Plonky3 = statement.prover;
        with_suite!(statement.options, S => {
            Stark::<S>::new(&statement, StdRng::from_seed([0; 32]))?.verify(proof)
        })
    })
}

/// The stack a call runs on. The widest statement taken needs half a mebibyte, for sums that
/// nest as deep as they have terms, and the BEAM's dirty schedulers have less to give.
const STACK: usize = 8 << 20;

/// Run `work` on a stack of its own, with a panic as a refusal. No one could catch a stack
/// that overflows, and it would take the caller's whole process with it.
fn caught<T: Send>(work: impl FnOnce() -> Result<T, Refusal> + Send) -> Result<T, Refusal> {
    let ended: io::Result<_> = thread::scope(|scope| {
        Ok(thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work)?.join())
    });
    let said = match ended {
        Ok(Ok(answer)) => return answer,
        Ok(Err(panic)) => match panic.downcast_ref::<String>() {
            Some(said) => said.clone(),
            None => panic.downcast_ref().map_or("a panic", |said: &&str| said).into(),
        },
        Err(error) => error.to_string(),
    };
    Err(Refusal::Stopped { said })
}
