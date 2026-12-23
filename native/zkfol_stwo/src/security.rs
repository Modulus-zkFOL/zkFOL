//! How much proof a statement needs: Stwo's parameters for the security asked for.
//!
//! Stwo counts its own security by a conjecture on decoding. This is what is proven, by unique
//! decoding on every round. A trace that breaks a rule passes with no more chance than the sum
//! of these, where `q` is the size of the field the challenges are from, near 2^124:
//!
//! - the messages balance all the same: `4 m / q`, for `m` of them over the whole trace, each
//!   of three values;
//! - the constraints add up to zero: one for each of them, over `q`;
//! - they agree at the point they are checked at: `8 h / q` for a trace of `h` rows, after a
//!   proof of work of 16 bits, which Stwo has at that step;
//! - an opened column is no polynomial, and their random sum is close to one: `s n / q`, for a
//!   sum of `s` terms and a code of `n` cells;
//! - a round of folding brings that sum closer to one than it was: it sums 16 words, each a
//!   sixteenth of the code, by the powers of one challenge, which is `15 / 16 n / q` on the
//!   first round and below `2 n / q` for all of them;
//! - no query meets the difference: `((1 + r) / 2)^k` for `k` of them on a code of rate `r`,
//!   after a proof of work of 16 bits.
//!
//! The two before the last follow from correlated agreement along curves (Ben-Sasson, Carmon,
//! Ishai, Kopparty and Saraf, 2020): `l m / q` for a sum, by the powers up to `l`, of words of
//! `m` cells. In a round of folding a cell also weighs less by the share of queries that the
//! rounds before refuse there, and the count stays what it is. Within half the code's distance
//! a sum is close to one codeword at the most. So a challenge is bad only if the sum meets that
//! codeword on a cell where the words do not all meet theirs, and a cell has at most `l` such
//! challenges, whatever it weighs.
//!
//! The count takes the hash to be as good as its digest is long, and the channel that draws the
//! challenges to be a random oracle. Prover and verifier both compute it from the statement, and
//! by sums, products and quotients alone, which every machine rounds alike.

use stwo::core::fields::m31::P;
use stwo::core::fri::{FriConfig, FriParams};
use stwo::core::pcs::PcsConfig;
use zkfol_field::Refusal;

/// The bits of work before the queries, and those that Stwo has before the point is drawn.
const WORK: u32 = 16;

/// How many times a round of folding halves the code, as a power of two.
const FOLD: u32 = 4;

/// The shortest and the longest codes, in cells to a coefficient, as powers of two.
const BLOWUPS: std::ops::RangeInclusive<u32> = 1..=3;

/// More queries than any level needs that the other terms let a statement reach.
const MOST_QUERIES: usize = 1 << 9;

/// What the parameters depend on.
pub struct Shape {
    pub log_height: u32,
    pub constraints: usize,
    /// Messages on a row.
    pub messages: usize,
    pub columns: usize,
    /// The terms of the random sum: one for each opening, and one more that Stwo has for each
    /// column of two.
    pub terms: usize,
}

/// Stwo's parameters for `security` bits, with more bytes than an honest proof takes at them.
pub fn config(shape: &Shape, security: u8) -> Result<(PcsConfig, usize), Refusal> {
    let halved = |bits: u32| (0..bits).fold(1.0, |chance: f64, _| chance / 2.0);
    let height = (1u64 << shape.log_height) as f64;
    let challenges = f64::from(P) * f64::from(P) * f64::from(P) * f64::from(P);
    let messages = shape.messages as f64 * height;
    // A count that reached the modulus would be a count of nothing.
    let limit = P as usize - 1;
    if messages > limit as f64 {
        let size = shape.messages << shape.log_height;
        return Err(Refusal::TooLarge { what: "lookup messages", size, limit });
    }

    let allowed = halved(security.into());
    // The longest code that reaches the level takes the fewest queries.
    let mut least = 1.0f64;
    for blowup in BLOWUPS.rev() {
        let code = height * (1u64 << blowup) as f64;
        let rest = (4.0 * messages
            + shape.constraints as f64
            + 8.0 * height * halved(WORK)
            + shape.terms as f64 * code
            + 2.0 * code)
            / challenges;
        least = least.min(rest);
        let missed = (1.0 + halved(blowup)) / 2.0;
        let mut chance = halved(WORK);
        for queries in 1..=MOST_QUERIES {
            chance *= missed;
            if rest + chance <= allowed {
                let params = FriParams::new(WORK, 0, blowup, queries, FOLD, 0);
                let config = FriConfig { params, trace_log_size: shape.log_height };
                let depth = (shape.log_height + blowup) as usize;
                let rounds = depth.div_ceil(FOLD as usize);
                // A cell takes five bytes at the most, a challenge four cells, a digest 32.
                let query =
                    5 * shape.columns + rounds * (20 << FOLD) + (4 + rounds) * (33 * depth + 40);
                let longest = 1000 + 20 * shape.terms + 200 * rounds + queries * query;
                return Ok((PcsConfig::from_fri_config(config), longest));
            }
        }
    }
    let reached = (0..security).rev().find(|&bits| least < halved(bits.into())).unwrap_or(0);
    Err(Refusal::SecurityOutOfReach { bits: security, reached })
}
