//! Every way a statement, a witness or a proof is refused.

use std::fmt;

use ethnum::I256;

/// Why a prover would not prove, or a verifier would not accept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The bytes are not a statement: `wanted` should stand at byte `at`.
    NotAStatement { at: usize, wanted: &'static str },
    /// The statement needs `size` of something this verifier takes only `limit` of.
    TooLarge { what: &'static str, size: usize, limit: usize },
    /// The security level asked for is below the least one accepted.
    SecurityTooLow { bits: u8, least: u8 },
    /// No parameters prove this statement at the level asked for.
    SecurityOutOfReach { bits: u8, reached: u8 },
    /// A cell is not a number from 0 to `most`, the largest its column may hold.
    CellOutOfRange { column: usize, row: usize, value: i64, most: I256 },
    /// The bound of a column does not hold its cells to numbers the field tells apart, or
    /// not as tightly as the statement asks.
    BoundTooWide { column: usize, bits: u32, limit: u32 },
    /// A multiset names a value the field does not tell apart from a smaller one.
    ValueOutOfRange { value: u64 },
    /// Under the bounds given, a factor of this constraint can reach the field's modulus.
    ConstraintWraps { root: usize },
    /// The witness is not as many columns, or as many rows, as the statement has.
    WitnessShape { columns: usize, rows: usize },
    /// The witness breaks one of the statement's rules, first at `row`. A multiset is not
    /// about any one row, and says 0.
    Violated { rule: Rule, index: usize, row: usize },
    /// The bytes are not a proof, or not the one way that proof is written.
    NotAProof,
    /// The proof is of a trace of another height than the statement fixes.
    OtherHeight,
    /// The proof does not establish the statement.
    Rejected { step: &'static str },
    /// The proof system stopped with an error, or panicked, before it had an answer.
    Stopped { said: String },
}

/// A rule of the statement, and what `index` counts in a refusal that names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// A constraint, by its place in the program.
    Root,
    /// A Word lookup, by its column.
    Word,
    /// A selection of a Selected group, counted across groups.
    Selected,
    /// A pair of a Permuted group, counted across groups.
    Permuted,
    /// A point tie.
    Tie,
    /// A composed read.
    Read,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::NotAStatement { at, wanted } => {
                write!(f, "not a statement: byte {at} should begin {wanted}")
            }
            Refusal::TooLarge { what, size, limit } => {
                write!(f, "the statement needs {size} {what}, the limit is {limit}")
            }
            Refusal::SecurityTooLow { bits, least } => {
                write!(f, "{bits} bits of security asked for, at least {least} are required")
            }
            Refusal::SecurityOutOfReach { bits: u8::MAX, reached } => {
                write!(f, "over 254 bits of security asked for, this statement reaches {reached}")
            }
            Refusal::SecurityOutOfReach { bits, reached } => {
                write!(f, "{bits} bits of security asked for, this statement reaches {reached}")
            }
            Refusal::CellOutOfRange { column, row, value, most } => {
                write!(f, "column {column} row {row} holds {value}, and may hold 0 to {most}")
            }
            Refusal::BoundTooWide { column, bits, limit } => {
                write!(
                    f,
                    "column {column} is bounded to {bits} bits, {limit} is the most it may be"
                )
            }
            Refusal::ValueOutOfRange { value } => {
                write!(f, "a multiset names {value}, which is not below the field's modulus")
            }
            Refusal::ConstraintWraps { root } => {
                write!(f, "constraint {root} can wrap around the field's modulus")
            }
            Refusal::WitnessShape { columns, rows } => {
                write!(f, "the witness should be {columns} columns of {rows} rows")
            }
            Refusal::Violated { rule, index, row } => {
                write!(f, "the witness breaks {rule:?} {index} at row {row}")
            }
            Refusal::NotAProof => write!(f, "the bytes are not a proof"),
            Refusal::OtherHeight => write!(f, "the proof is of a trace of another height"),
            Refusal::Rejected { step } => write!(f, "the proof fails at {step}"),
            Refusal::Stopped { said } => write!(f, "the proof system stopped: {said}"),
        }
    }
}

impl std::error::Error for Refusal {}
