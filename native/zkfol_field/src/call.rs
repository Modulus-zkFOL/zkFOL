//! What a prover crate does around its proof system.

use std::{io, thread};

use crate::{bounds, witness, Options, Prover, Refusal, Spec, Statement};

/// What a prover crate answers: the bytes of a statement, and of a proof of it.
pub type Proved = Result<(Vec<u8>, Vec<u8>), Refusal>;

/// The statement that `prover` proves of `witness`, its columns after `spec`'s public ones: the
/// bytes, those bytes read, and the whole trace.
///
/// A witness that breaks a rule is refused by the rule, and so is a statement that the field
/// has no room for.
#[allow(clippy::type_complexity)]
pub fn stated(
    prover: Prover,
    spec: &[u8],
    witness: &[Vec<i64>],
    options: &Options,
) -> Result<(Vec<u8>, Statement, Vec<Vec<i64>>), Refusal> {
    let read = Spec::read(spec)?;
    let cells = [&read.public, witness].concat();
    witness::check(&read, &cells)?;
    let bounds = bounds::plan(&read, witness, options)?;
    let bytes = Statement::write(prover, options, &bounds, spec);
    // What is proved is what a verifier will read.
    let statement = Statement::read(&bytes)?;
    Ok((bytes, statement, cells))
}

/// Refuse a statement that needs more than `limit` of something.
pub fn limited(what: &'static str, size: usize, limit: usize) -> Result<(), Refusal> {
    match size <= limit {
        true => Ok(()),
        false => Err(Refusal::TooLarge { what, size, limit }),
    }
}

/// The stack a call runs on. The widest statement taken needs half a mebibyte, for sums that
/// nest as deep as they have terms, and the BEAM's dirty schedulers have less to give.
const STACK: usize = 8 << 20;

/// Run `work` on a stack of its own, with a panic as a refusal. No one could catch a stack
/// that overflows, and it would take the caller's whole process with it.
pub fn caught<T: Send>(work: impl FnOnce() -> Result<T, Refusal> + Send) -> Result<T, Refusal> {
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
