//! The prover crates' way in from the BEAM: bytes in and bytes out.
//!
//! A crate says [`nifs!`](crate::nifs) with its Elixir module, its name and the package it
//! stands on. That puts [`proved`] and [`verified`] around its own `prove` and `verify`, on the
//! dirty CPU schedulers, since a proof holds its thread for longer than an ordinary scheduler
//! may be held.

use rustler::{Binary, Env, NewBinary, NifMap, NifStruct, NifTaggedEnum, NifUnitEnum};

use crate::{Options, Proved, Refusal, Statement};

/// The three functions of a prover crate, in the Elixir module that is named first.
#[macro_export]
macro_rules! nifs {
    ($module:literal, $name:literal, $package:literal) => {
        #[rustler::nif(schedule = "DirtyCpu")]
        fn prove<'a>(
            env: rustler::Env<'a>,
            spec: rustler::Binary,
            witness: rustler::Binary,
            rows: usize,
            settings: $crate::nif::Settings,
        ) -> Result<(rustler::Binary<'a>, rustler::Binary<'a>), $crate::nif::Reason> {
            $crate::nif::proved(env, spec, witness, rows, settings, crate::prove)
        }

        #[rustler::nif(schedule = "DirtyCpu")]
        fn verify(
            statement: rustler::Binary,
            proof: rustler::Binary,
        ) -> Result<$crate::nif::Proven, $crate::nif::Reason> {
            $crate::nif::verified(statement, proof, crate::verify)
        }

        #[rustler::nif]
        fn backend() -> String {
            let locked = $crate::nif::locked(include_str!("../Cargo.lock"), $package);
            format!("{}-{locked}", $name)
        }

        rustler::init!($module);
    };
}

/// Where `lock`, a lock file, has `package`: its git revision, or else its version.
pub fn locked<'a>(lock: &'a str, package: &str) -> &'a str {
    let mut packages = lock.split("[[package]]");
    let name = format!("name = \"{package}\"\n");
    let found = packages.find(|entry| entry.contains(&name)).expect("a locked package");
    match found.split_once('#') {
        Some((_source, revision)) => &revision[..7],
        None => found.split('"').nth(3).expect("a package has a version"),
    }
}

#[derive(NifUnitEnum)]
enum Field {
    Goldilocks,
    KoalaBear,
    Pallas,
    Mersenne31,
    Binary,
}

#[derive(NifMap)]
pub struct Settings {
    field: Field,
    private: bool,
    security_bits: u64,
}

impl From<Settings> for Options {
    fn from(settings: Settings) -> Self {
        Options {
            field: match settings.field {
                Field::Goldilocks => crate::Field::Goldilocks,
                Field::KoalaBear => crate::Field::KoalaBear,
                Field::Pallas => crate::Field::Pallas,
                Field::Mersenne31 => crate::Field::Mersenne31,
                Field::Binary => crate::Field::Binary,
            },
            // No proof reaches as many as a byte holds, so more than that is refused too.
            security: settings.security_bits.try_into().unwrap_or(u8::MAX),
            private: settings.private,
        }
    }
}

/// What a proof establishes, read off the statement it was checked against.
#[derive(NifStruct)]
#[module = "Zkfol.FieldProver.Proven"]
pub struct Proven {
    public: Vec<Vec<i64>>,
    field: Field,
    security_bits: u8,
    private: bool,
}

/// A refusal as `Zkfol.Refusal` spells it: one reason for each thing a caller can do about
/// it, and what was said.
#[derive(NifTaggedEnum)]
pub enum Reason {
    StatementUnread(Said),
    StatementTooLarge(Said),
    FieldTooNarrow(Said),
    SecurityOutOfReach(Said),
    WitnessRefused(Said),
    VerifierRejected(Said),
    ProverFailed(Said),
}

#[derive(NifMap)]
pub struct Said {
    said: String,
}

impl From<Refusal> for Reason {
    fn from(refusal: Refusal) -> Self {
        let said = Said { said: refusal.to_string() };
        match refusal {
            Refusal::NotAStatement { .. } => Reason::StatementUnread(said),
            Refusal::TooLarge { .. } => Reason::StatementTooLarge(said),
            Refusal::CellOutOfRange { .. }
            | Refusal::BoundTooWide { .. }
            | Refusal::ValueOutOfRange { .. }
            | Refusal::ConstraintWraps { .. } => Reason::FieldTooNarrow(said),
            Refusal::SecurityTooLow { .. } | Refusal::SecurityOutOfReach { .. } => {
                Reason::SecurityOutOfReach(said)
            }
            Refusal::WitnessShape { .. } | Refusal::Violated { .. } => {
                Reason::WitnessRefused(said)
            }
            Refusal::NotAProof | Refusal::OtherHeight | Refusal::Rejected { .. } => {
                Reason::VerifierRejected(said)
            }
            Refusal::Stopped { .. } => Reason::ProverFailed(said),
        }
    }
}

/// `prove` on `spec` and `witness`, the cells of its private columns, column after column, each
/// a big-endian i64: the bytes of the statement and of the proof.
pub fn proved<'a>(
    env: Env<'a>,
    spec: Binary,
    witness: Binary,
    rows: usize,
    settings: Settings,
    prove: impl FnOnce(&[u8], &[Vec<i64>], &Options) -> Proved,
) -> Result<(Binary<'a>, Binary<'a>), Reason> {
    let cell = |bytes: &[u8]| i64::from_be_bytes(bytes.try_into().unwrap());
    let columns: Vec<Vec<i64>> = witness
        .chunks_exact(8 * rows)
        .map(|column| column.chunks_exact(8).map(cell).collect())
        .collect();
    let (statement, proof) = prove(&spec, &columns, &settings.into())?;
    Ok((binary(env, &statement), binary(env, &proof)))
}

/// What `proof` establishes, if by `verify` it does establish `statement`, from their bytes
/// alone.
pub fn verified(
    statement: Binary,
    proof: Binary,
    verify: impl FnOnce(&[u8], &[u8]) -> Result<(), Refusal>,
) -> Result<Proven, Reason> {
    verify(&statement, &proof)?;
    let Statement { options, spec, .. } = Statement::read(&statement)?;
    Ok(Proven {
        public: spec.public,
        field: match options.field {
            crate::Field::Goldilocks => Field::Goldilocks,
            crate::Field::KoalaBear => Field::KoalaBear,
            crate::Field::Pallas => Field::Pallas,
            crate::Field::Mersenne31 => Field::Mersenne31,
            crate::Field::Binary => Field::Binary,
        },
        security_bits: options.security,
        private: options.private,
    })
}

fn binary<'a>(env: Env<'a>, bytes: &[u8]) -> Binary<'a> {
    let mut binary = NewBinary::new(env, bytes.len());
    binary.as_mut_slice().copy_from_slice(bytes);
    binary.into()
}
