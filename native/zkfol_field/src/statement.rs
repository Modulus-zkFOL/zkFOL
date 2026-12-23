//! What a field proof is checked against: the `ZKFP` bytes, version 1.
//!
//! The compiler's statement says what holds. A field proof also depends on which prover made
//! it, over which field, at which settings, and on the bound every column was held to, so its
//! statement wraps the compiler's with those:
//!
//! ```text
//! magic      4   "ZKFP"
//! version    1   0x01
//! prover     1   1 = Plonky3, 2 = halo2, 3 = Stwo, 4 = Binius64
//! field      1   1 = Goldilocks, 2 = KoalaBear, 3 = Pallas, 4 = Mersenne31, 5 = binary, one
//!                that the prover proves over
//! security   1   the bits of security the proof must reach, at least 100
//! private    1   0 = no privacy claimed, 1 = zero knowledge, from a prover that has it
//! bounds         n x u8, a 32-bit big-endian count first, one per column:
//!                0 = public, 1 = Boolean, w from 2 to 63 = every cell in [0, 2^w), and
//!                the modulus's own length = nothing to check
//! spec           the ZKFS bytes, unchanged, to the end
//! ```
//!
//! Everything a verifier needs is in there. Of the witness there are the public columns, the
//! trace's length and what [`bounds`](crate::bounds) says the bounds tell. A prover absorbs
//! [`Statement::digest`], the SHA-256 of all of it, before its first commitment.

use ethnum::I256;
use sha2::{Digest, Sha256};

use crate::bounds::{self, Bound};
use crate::reader::Reader;
use crate::{Refusal, Spec};

const MAGIC: &[u8; 4] = b"ZKFP";
const VERSION: u8 = 1;

/// The least security accepted, in bits. The level is in the statement, so a verifier without a
/// floor would take whatever level the statement's writer chose.
pub const LEAST_SECURITY: u8 = 100;

/// The proof system a statement is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Prover {
    Plonky3 = 1,
    Halo2 = 2,
    Stwo = 3,
    Binius = 4,
}

impl Prover {
    /// The fields it proves over, the one it takes unasked first.
    pub const fn fields(self) -> &'static [Field] {
        match self {
            Prover::Plonky3 => &[Field::Goldilocks, Field::KoalaBear],
            Prover::Halo2 => &[Field::Pallas],
            Prover::Stwo => &[Field::Mersenne31],
            Prover::Binius => &[Field::Binary],
        }
    }

    /// Whether it can hide a witness.
    pub const fn hides(self) -> bool {
        matches!(self, Prover::Plonky3 | Prover::Halo2)
    }
}

/// The field the constraints are checked in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum Field {
    /// `2^64 - 2^32 + 1`
    #[default]
    Goldilocks = 1,
    /// `2^31 - 2^24 + 1`
    KoalaBear = 2,
    /// The scalars of the curve Pallas, just past `2^254`.
    Pallas = 3,
    /// `2^31 - 1`
    Mersenne31 = 4,
    /// Words of 64 bits, and arithmetic modulo `2^64`, for a proof over the field of `2^128`
    /// elements. No product of words may be asked to be zero, since it can be with no factor
    /// that is.
    Binary = 5,
}

impl Field {
    pub const fn modulus(self) -> I256 {
        match self {
            Field::Goldilocks => I256::new(0xffff_ffff_0000_0001),
            Field::KoalaBear => I256::new(0x7f00_0001),
            Field::Pallas => {
                let low = 0x2246_98fc_0994_a8dd_8c46_eb21_0000_0001;
                I256::from_words(0x4000_0000_0000_0000_0000_0000_0000_0000, low)
            }
            Field::Mersenne31 => I256::new(0x7fff_ffff),
            Field::Binary => I256::new(1 << 64),
        }
    }

    /// The bit length of the modulus.
    pub fn bits(self) -> u32 {
        I256::BITS - self.modulus().leading_zeros()
    }
}

/// What a caller of a prover chooses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    pub field: Field,
    /// The proven bits of security the proof must reach, at least [`LEAST_SECURITY`].
    pub security: u8,
    /// Hide the witness behind a zero-knowledge proof.
    pub private: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { field: Field::default(), security: LEAST_SECURITY, private: false }
    }
}

/// A field proof's statement. One that was [read](Statement::read) cannot wrap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub prover: Prover,
    pub options: Options,
    /// One per column.
    pub bounds: Vec<Bound>,
    pub spec: Spec,
    /// The SHA-256 of the statement's bytes.
    pub digest: [u8; 32],
}

impl Statement {
    /// Write a statement around `spec`, the `ZKFS` bytes.
    pub fn write(prover: Prover, options: &Options, bounds: &[Bound], spec: &[u8]) -> Vec<u8> {
        let settings =
            [prover as u8, options.field as u8, options.security, options.private.into()];
        let count = (bounds.len() as u32).to_be_bytes();
        let bounds = bounds.iter().map(|bound| match *bound {
            Bound::Public => 0,
            Bound::Bits(bits) => bits as u8,
        });
        MAGIC
            .iter()
            .chain(&[VERSION])
            .chain(&settings)
            .chain(&count)
            .copied()
            .chain(bounds)
            .chain(spec.iter().copied())
            .collect()
    }

    /// Read a statement that `prover` is to check, and refuse one that is for another.
    pub fn read_for(prover: Prover, bytes: &[u8]) -> Result<Statement, Refusal> {
        let statement = Statement::read(bytes)?;
        match statement.prover == prover {
            true => Ok(statement),
            false => Err(Refusal::NotAStatement { at: 5, wanted: "this prover's number" }),
        }
    }

    /// Read a statement, and refuse one whose bounds let a constraint wrap.
    pub fn read(bytes: &[u8]) -> Result<Statement, Refusal> {
        let mut r = Reader::new(bytes);
        r.expect(MAGIC, "ZKFP")?;
        r.expect(&[VERSION], "version 1")?;
        let refusal = r.refuse("a known prover");
        let prover = match r.u8()? {
            1 => Prover::Plonky3,
            2 => Prover::Halo2,
            3 => Prover::Stwo,
            4 => Prover::Binius,
            _ => return Err(refusal),
        };
        let refusal = r.refuse("a field the prover proves over");
        let field = r.u8()?;
        let mut fields = prover.fields().iter().copied();
        let field = fields.find(|&own| own as u8 == field).ok_or(refusal)?;
        let security = r.u8()?;
        if security < LEAST_SECURITY {
            return Err(Refusal::SecurityTooLow { bits: security, least: LEAST_SECURITY });
        }
        let refusal = r.refuse("0 for privacy, or 1 where the prover can hide a witness");
        let private = match r.u8()? {
            0 => false,
            1 if prover.hides() => true,
            _ => return Err(refusal),
        };
        let refusal = r.refuse("one bound per column, public ones for the public columns");
        let bounds = r.list(1, |r| {
            Ok(match r.u8()? {
                0 => Bound::Public,
                bits => Bound::Bits(bits.into()),
            })
        })?;
        let spec = Spec::from(r)?;
        let public = |(column, bound): (usize, &Bound)| {
            (*bound == Bound::Public) == (column < spec.public.len())
        };
        if bounds.len() != spec.num_cols || !bounds.iter().enumerate().all(public) {
            return Err(refusal);
        }
        bounds::check(&spec, &bounds, field)?;
        let options = Options { field, security, private };
        Ok(Statement { prover, options, bounds, spec, digest: Sha256::digest(bytes).into() })
    }
}
