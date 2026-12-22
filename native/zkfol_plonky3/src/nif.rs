//! The BEAM's way in: bytes in and bytes out, on the dirty CPU schedulers, since a proof
//! holds its thread for longer than an ordinary scheduler may be held.

use rustler::{Binary, Env, NewBinary, NifMap, NifStruct, NifTaggedEnum, NifUnitEnum};
use zkfol_field::Statement;

use crate::{Options, Refusal};

#[derive(NifUnitEnum)]
enum Field {
    Goldilocks,
    KoalaBear,
}

#[derive(NifMap)]
struct Settings {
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
            },
            // No proof reaches as many as a byte holds, so more than that is refused too.
            security: settings.security_bits.try_into().unwrap_or(u8::MAX),
            private: settings.private,
        }
    }
}

/// What a proof establishes, read off the statement it was checked against.
#[derive(NifStruct)]
#[module = "Zkfol.Plonky3.Proven"]
struct Proven {
    public: Vec<Vec<i64>>,
    field: Field,
    security_bits: u8,
    private: bool,
}

/// A refusal as `Zkfol.Refusal` spells it: one reason for each thing a caller can do about
/// it, and what was said.
#[derive(NifTaggedEnum)]
enum Reason {
    StatementUnread(Said),
    FieldTooNarrow(Said),
    SecurityOutOfReach(Said),
    WitnessRefused(Said),
    VerifierRejected(Said),
    ProverFailed(Said),
}

#[derive(NifMap)]
struct Said {
    said: String,
}

impl From<Refusal> for Reason {
    fn from(refusal: Refusal) -> Self {
        let said = Said { said: refusal.to_string() };
        match refusal {
            Refusal::NotAStatement { .. } | Refusal::TooLarge { .. } => {
                Reason::StatementUnread(said)
            }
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

/// Prove `spec` on `witness`, the cells of its private columns, column after column, each a
/// big-endian i64.
#[rustler::nif(schedule = "DirtyCpu")]
fn prove<'a>(
    env: Env<'a>,
    spec: Binary<'a>,
    witness: Binary<'a>,
    rows: usize,
    settings: Settings,
) -> Result<(Binary<'a>, Binary<'a>), Reason> {
    let cell = |bytes: &[u8]| i64::from_be_bytes(bytes.try_into().unwrap());
    let columns: Vec<Vec<i64>> = witness
        .chunks_exact(8 * rows)
        .map(|column| column.chunks_exact(8).map(cell).collect())
        .collect();
    let (statement, proof) = crate::prove(&spec, &columns, &settings.into())?;
    Ok((binary(env, &statement), binary(env, &proof)))
}

/// What `proof` establishes, if it does establish `statement`, from their bytes alone.
#[rustler::nif(schedule = "DirtyCpu")]
fn verify(statement: Binary, proof: Binary) -> Result<Proven, Reason> {
    crate::verify(&statement, &proof)?;
    let Statement { options, spec, .. } = Statement::read(&statement)?;
    Ok(Proven {
        public: spec.public,
        field: match options.field {
            crate::Field::Goldilocks => Field::Goldilocks,
            crate::Field::KoalaBear => Field::KoalaBear,
        },
        security_bits: options.security,
        private: options.private,
    })
}

/// Plonky3 at the revision it is pinned to, read off the lock file so it moves with the pin.
#[rustler::nif]
fn backend() -> String {
    let revision = include_str!("../Cargo.lock")
        .split("[[package]]")
        .find(|package| package.contains("name = \"p3-batch-stark\"\n"))
        .and_then(|package| package.split_once('#'))
        .and_then(|(_source, revision)| revision.get(..7))
        .expect("p3-batch-stark is locked to a git revision");
    format!("plonky3-{revision}")
}

fn binary<'a>(env: Env<'a>, bytes: &[u8]) -> Binary<'a> {
    let mut binary = NewBinary::new(env, bytes.len());
    binary.as_mut_slice().copy_from_slice(bytes);
    binary.into()
}

rustler::init!("Elixir.Zkfol.Plonky3.Native");
