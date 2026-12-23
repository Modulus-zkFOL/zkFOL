//! How many queries a proof makes for the security asked for.
//!
//! Binius64 counts its queries alone, and for a level it fixes at 96 bits. This is the whole
//! count, by unique decoding on every round. A forged proof passes with no more chance than the
//! sum of these, where `q = 2^128` is the size of the field the challenges are from, `a` and `z`
//! are the AND and the ZERO constraints and `w` the words of the wider of the two segments, the
//! public and the committed one, each as a power of two rounded up:
//!
//! - the AND constraints hold on a random point, whose first three coordinates are fixed in a way
//!   that loses nothing: `(a - 3) / q`. The prover's polynomial in the bit of a word is the true
//!   one, of degree 127: `127 / q`. Its sumcheck has degree 3: `3 a / q`;
//! - the ZERO constraints hold at a random bit and row, `(63 + max(a, z)) / q`, and the factors
//!   that pad the four kinds of constraint to that point are not zero, `4 max(a, z) / q`;
//! - the operands of the constraints are the words they name, shifted: a batch of fourteen
//!   claims, `4 / q`, and a sumcheck of degree 2 over `37 + w` rounds;
//! - the public words and the committed ones are what they are: a ring switch each, `14 / q`, and
//!   a sumcheck of degree 2 over the logarithm of their field elements, two words to one;
//! - a fold of the code brings a word that is far from it no nearer, but with chance `m / q` for
//!   words of `m` cells, and that sums to below `2 n / q` for a code of `n` cells;
//! - no query meets the difference: `((1 + r) / 2)^k` for `k` of them on a code of rate `r`.
//!
//! The fold follows from correlated agreement on lines within the unique decoding radius
//! (Ben-Sasson, Carmon, Ishai, Kopparty and Saraf, 2020), as FRI-Binius has it (Diamond and Posen,
//! 2024): two words of `m` cells that a challenge sums are both close to codewords, or the sum is
//! far but for `m` challenges. The words of a fold are half the code it folds, or a column of the
//! code that a batch interleaves, so all of them together have fewer cells than `2 n`.
//!
//! The count takes the hash to be as good as its digest is long, and the transcript to be a
//! random oracle. Prover and verifier both compute it from the statement's circuit, and by sums,
//! products and quotients alone, which every machine rounds alike.

use binius_core::constraint_system::{ConstraintSystem, InoutSegment};
use zkfol_field::Refusal;

/// The rate of the code, as the logarithm of its inverse: a quarter.
pub const RATE: usize = 2;

/// More queries than any level needs that the other terms let a statement reach.
const MOST_QUERIES: usize = 1 << 9;

/// The queries that `security` bits take, for the circuit `cs`.
pub fn queries(cs: &ConstraintSystem, security: u8) -> Result<usize, Refusal> {
    let halved = |bits: u32| (0..bits).fold(1.0, |chance: f64, _| chance / 2.0);
    let and = cs.log_and_constraints().unwrap_or(0);
    let point = and.max(cs.log_zero_constraints().unwrap_or(0));
    let words = cs.log_segment_words(InoutSegment::Public);
    let public = cs.log_public_words(InoutSegment::Public);
    let code = (1u64 << (words - 1 + RATE)) as f64;
    let rounds = and.saturating_sub(3)
        + 127
        + 3 * and
        + 63
        + 5 * point
        + 4
        + 2 * (37 + words)
        + 2 * 14
        + 2 * public.saturating_sub(1)
        + 2 * (words - 1);
    let rest = (rounds as f64 + 2.0 * code) * halved(128);

    let allowed = halved(security.into());
    let missed = (1.0 + halved(RATE as u32)) / 2.0;
    let mut chance = 1.0;
    for queries in 1..=MOST_QUERIES {
        chance *= missed;
        if rest + chance <= allowed {
            return Ok(queries);
        }
    }
    let reached = (0..security).rev().find(|&bits| rest < halved(bits.into())).unwrap_or(0);
    Err(Refusal::SecurityOutOfReach { bits: security, reached })
}
