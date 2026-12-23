//! The one pinned Zinc+ configuration, at three cell widths.
//!
//! zinc-plus parameterizes its protocol over a tower of type choices
//! (ZincTypes, holding three ZipTypes, one PCS instantiation per column
//! type) but ships no concrete instantiation outside its e2e bench. The
//! tier macro is that instantiation, written once: unit structs, no
//! type parameters, no restated bounds. The shared choices mirror the
//! bench: i128 challenges, a Montgomery field over four u64 limbs,
//! Miller-Rabin, IPRS over F7340033. A tier is its cell, codeword, and
//! combination-ring types; binary columns keep i64 codewords at every
//! width, since bits never hold big values.
//!
//! The pin is `ad21f9e`, three commits past `55bf115`. None of the three
//! changes what this file records at `55bf115`, so those notes hold for it.
//! There the type called `MillerRabin` runs Baillie-PSW, a
//! base-2 Miller-Rabin round and then a strong Lucas test. Its own doc says
//! the name is historical and why one round was not enough for a prime the
//! prover can steer.
//!
//! The NTT modulus is where we leave the paper's own instantiation, which
//! benchmarks over F65537 (ePrint 2026/855, section 2). A radix-8 NTT needs
//! a root of unity of order `codeword_len`, and a codeword is
//! `row_len * REP_FACTOR`, so the ceiling is the largest power of two
//! dividing `p - 1`, over 8. For F65537 that is `2^16 / 8`, capping
//! `row_len` at 8192, which binds: `balanced_row_len` reaches for roughly
//! `16 * sqrt(poly_size)` and passes 8192 at about a million trace rows.
//!
//! F7340033 is the fix, and it is not ours: it arrives as a commit of
//! `mariari/zinc-plus`, "a 23-bit NTT field admitting 2^20 codewords", which
//! is on no branch of `NethermindEth/zinc-plus`. `7340033 - 1 = 7 * 2^20`, so
//! the ceiling is `2^20 / 8 = 131072`, which `balanced_row_len` would not
//! reach until roughly 67 million trace rows.
//!
//! This header used to call that the one commit the fork carries. Counted on
//! 2026-12-13 against every branch of `NethermindEth/zinc-plus`, the fork
//! carries 51 commits of its own at the `55bf115` pin, 31 at `66776a3` and 11
//! at `b87cbc7`. Six of the 51 are verifier changes the fork titles
//! "Soundness:", so the pin is a reviewed dependency only as far as the fork
//! has been reviewed.

use crypto_bigint::U64;
use crypto_primitives::{
    crypto_bigint_int::Int, crypto_bigint_monty::MontyField, crypto_bigint_uint::Uint,
};
use zinc_poly::univariate::{
    binary::{BinaryPoly, BinaryPolyInnerProduct},
    dense::{DensePolyInnerProduct, DensePolynomial},
};
use zinc_primality::MillerRabin;
use zinc_protocol::ZincTypes;
use zinc_utils::inner_product::{MBSInnerProduct, ScalarProduct};
use zip_plus::{
    code::iprs::{IprsCode, PnttConfig7340033},
    pcs::structs::{ZipPlus, ZipPlusParams, ZipTypes},
};

/// Degree + 1 of the protocol's polynomials, including the trace.
pub const D: usize = 32;
const INT_LIMBS: usize = U64::LIMBS;
/// Four limbs, so the projecting prime is a 256-bit one.
///
/// At the `55bf115` pin `ZincTypes::FIXED_PROJECTING_PRIME` is `None` unless a
/// bundle sets it, and no bundle here does. So the prime of step 1 is drawn
/// from the transcript after the witness commitments, at exactly the width of
/// `Fmod`, which is this many limbs. The fixed secp256k1 prime this comment
/// used to name is what `66776a3` projected through; the pin's own doc on that
/// constant says pinning one is only for arithmetizations that hold modulo that
/// specific prime.
pub const FIELD_LIMBS: usize = U64::LIMBS * 4;
/// Repetition factor for the linear code, an inverse rate.
pub const REP_FACTOR: usize = 8;
/// Codeword positions the verifier asks for at an opening, one tier's
/// standing for all of them: every ZipTypes here declares the same count.
///
/// It is 100, and it should stay there. At inverse rate 8 the 1.5 Johnson
/// bound puts the proximity radius at 1/2 (ePrint 2026/855 Theorem 3.4), so an
/// opening is worth one bit and 100 of them buy the paper's stated 100 bit
/// target. It is not slack to spend on proof size; see the derivation in
/// `analysis/PROOF_SIZE.md`.
pub const NUM_COLUMN_OPENINGS: usize = <BinaryCfg as ZipTypes>::NUM_COLUMN_OPENINGS;

/// Widest row the IPRS encoder is known to survive, in cells.
///
/// Above this the radix-8 NTT butterfly overflows its codeword type. Upstream
/// knows the check is missing and says so in `IprsCode`'s own TODO: "Calculate
/// max expected `Zt::Cw::COEFF_BIT_WIDTH` to ensure in advance that the
/// encoding will not overflow".
///
/// The mechanism is the depth heuristic, not the row width as such.
/// `new_with_optimal_depth` steps from three radix-8 stages to four at exactly
/// `row_len` 32768, and each stage adds about 26 bits of growth, eight terms
/// each scaled by a twiddle under the 7340033 modulus. Three stages fit i128
/// comfortably; four do not.
///
/// Measured per tier against zinc-plus `b87cbc7`, walking `row_len` up until
/// the encoder gives out, and again on 2026-12-12 against the `55bf115` pin
/// with the same result. It was never re-measured against `66776a3`, the pin
/// between the two:
///
/// ```text
///     i64  widest that encodes and verifies:  16384   first failure: 32768 panicked
///  int768  widest that encodes and verifies:  65536   first failure: none
/// int7040  widest that encodes and verifies:  65536   first failure: none
/// ```
///
/// The wide tiers reached the probe's own ceiling rather than their own. That
/// is not licence to raise this constant for them: the probe fills cells with
/// small counting values, so a 7040 bit cell held a 16 bit number and had
/// thousands of bits of slack that a real statement would spend. A wide tier
/// carrying wide values could give out sooner than i64, not later. So the cap
/// stays flat and conservative until someone measures the tiers at full value
/// magnitude, or derives the bound properly.
pub const MAX_SAFE_ROW_LEN: usize = 16384;

/// Prover-side overflow checks, on.
///
/// The upstream bench runs them off, and a bench is right to. A prover that
/// answers a chain is not: with them off, an encoder that overflows produces a
/// codeword that is not an encoding of anything, and the verifier reports a
/// proximity failure rather than the overflow. That is exactly what a trace at
/// `row_len` 32768 did here until these were turned on, at which point it says
/// "Addition overflow" in the radix-8 butterfly instead. Measured cost: within
/// noise up to 4096 trace rows, about 7% at 16384 and 14% at 65536.
pub const PERFORM_CHECKS: bool = zinc_utils::CHECKED;
/// Overflow-checked arithmetic in the codes and the verifier: a combination
/// that wrapped would hold only modulo 2^k, where the code is far sparser.
pub const CHECK_OVERFLOW: bool = zinc_utils::CHECKED;

pub type F = MontyField<FIELD_LIMBS>;
type Fmod = Uint<FIELD_LIMBS>;
type Chal = i128;

type CombR = Int<{ INT_LIMBS * 6 }>;
pub type BigInt = Int<12>;
type BigCw = Int<13>;
type BigCombR = Int<18>;
pub type HugeInt = Int<110>;
type HugeCw = Int<111>;
type HugeCombR = Int<113>;

/// One width tier: the PCS over binary, arbitrary, and integer columns,
/// the ZincTypes wiring, the public-parameter tuple, and its setup.
macro_rules! tier {
    ($doc:literal, $binary:ident, $arbitrary:ident, $int_cfg:ident, $cfg:ident,
     $pp:ident, $setup:ident, $int:ty, $cw:ty, $comb:ty) => {
        #[doc = concat!("The PCS over binary-polynomial columns, ", $doc)]
        #[derive(Clone, Copy, Debug)]
        pub struct $binary;

        impl ZipTypes for $binary {
            const NUM_COLUMN_OPENINGS: usize = 100;
            type Eval = BinaryPoly<D>;
            type Cw = DensePolynomial<i64, D>;
            type Fmod = Fmod;
            type PrimeTest = MillerRabin;
            type Chal = Chal;
            type Pt = i128;
            type CombR = $comb;
            type Comb = DensePolynomial<$comb, D>;
            type EvalDotChal = BinaryPolyInnerProduct<Chal, D>;
            type CombDotChal = DensePolyInnerProduct<$comb, Chal, $comb, MBSInnerProduct, D>;
            type ArrCombRDotChal = MBSInnerProduct;
        }

        #[doc = concat!("The PCS over arbitrary-polynomial columns, ", $doc)]
        #[derive(Clone, Copy, Debug)]
        pub struct $arbitrary;

        impl ZipTypes for $arbitrary {
            const NUM_COLUMN_OPENINGS: usize = 100;
            type Eval = DensePolynomial<$int, D>;
            type Cw = DensePolynomial<$cw, D>;
            type Fmod = Fmod;
            type PrimeTest = MillerRabin;
            type Chal = Chal;
            type Pt = i128;
            type CombR = $comb;
            type Comb = DensePolynomial<$comb, D>;
            type EvalDotChal = DensePolyInnerProduct<$int, Chal, $comb, MBSInnerProduct, D>;
            type CombDotChal = DensePolyInnerProduct<$comb, Chal, $comb, MBSInnerProduct, D>;
            type ArrCombRDotChal = MBSInnerProduct;
        }

        #[doc = concat!("The PCS over integer columns, ", $doc)]
        #[derive(Clone, Copy, Debug)]
        pub struct $int_cfg;

        impl ZipTypes for $int_cfg {
            const NUM_COLUMN_OPENINGS: usize = 100;
            type Eval = $int;
            type Cw = $cw;
            type Fmod = Fmod;
            type PrimeTest = MillerRabin;
            type Chal = Chal;
            type Pt = i128;
            type CombR = $comb;
            type Comb = $comb;
            type EvalDotChal = ScalarProduct;
            type CombDotChal = ScalarProduct;
            type ArrCombRDotChal = MBSInnerProduct;
        }

        #[doc = concat!("The protocol configuration ", $doc)]
        #[derive(Clone, Copy, Debug)]
        pub struct $cfg;

        impl ZincTypes<D> for $cfg {
            type Int = $int;
            type Chal = Chal;
            type Pt = i128;
            type Fmod = Fmod;
            type PrimeTest = MillerRabin;

            type BinaryZt = $binary;
            type ArbitraryZt = $arbitrary;
            type IntZt = $int_cfg;

            type BinaryLc = IprsCode<$binary, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>;
            type ArbitraryLc = IprsCode<$arbitrary, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>;
            type IntLc = IprsCode<$int_cfg, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>;
        }

        pub type $pp = (
            ZipPlusParams<$binary, IprsCode<$binary, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>>,
            ZipPlusParams<
                $arbitrary,
                IprsCode<$arbitrary, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>,
            >,
            ZipPlusParams<
                $int_cfg,
                IprsCode<$int_cfg, PnttConfig7340033, REP_FACTOR, CHECK_OVERFLOW>,
            >,
        );

        /// Public parameters at the commitment shape `balanced_row_len` picks,
        /// or at a caller's own `row_len`. The optimal-depth heuristic wants
        /// 8^depth | rows; traces under 64 rows sit below that grain, so they
        /// take the deepest depth that divides.
        pub fn $setup(
            num_vars: usize,
            cols: usize,
            row_len: Option<usize>,
        ) -> Result<$pp, String> {
            let poly_size = 1 << num_vars;
            let row_len = row_len.unwrap_or_else(|| {
                balanced_row_len(
                    poly_size,
                    cols,
                    std::mem::size_of::<$cw>(),
                    std::mem::size_of::<$comb>(),
                )
            });

            // One block per tuple slot, each inferring its own code type.
            macro_rules! code {
                () => {
                    IprsCode::new_with_optimal_depth(row_len)
                        .or_else(|_| IprsCode::new(row_len, num_vars / 3))
                        .map_err(|e| format!("code setup: {e:?}"))?
                };
            }

            Ok((
                ZipPlus::setup(poly_size, code!()),
                ZipPlus::setup(poly_size, code!()),
                ZipPlus::setup(poly_size, code!()),
            ))
        }
    };
}

tier!(
    "at i64 cells, the bench's own width.",
    BinaryCfg,
    ArbitraryCfg,
    IntCfg,
    Cfg,
    Pp,
    setup_pp,
    i64,
    i128,
    CombR
);

tier!(
    "at 768-bit cells, for big-value statements.",
    BigBinaryCfg,
    BigArbitraryCfg,
    BigIntCfg,
    BigCfg,
    BigPp,
    setup_big_pp,
    BigInt,
    BigCw,
    BigCombR
);

tier!(
    "at 7040-bit cells, for the flagship statements.",
    HugeBinaryCfg,
    HugeArbitraryCfg,
    HugeIntCfg,
    HugeCfg,
    HugePp,
    setup_huge_pp,
    HugeInt,
    HugeCw,
    HugeCombR
);

/// The commitment shape that minimises proof size.
///
/// A Zip+ proof carries one combined row of `row_len` `CombR` entries and
/// `NUM_COLUMN_OPENINGS` column openings of `poly_size / row_len` `Cw` entries
/// per committed column. Those two terms trade against each other and their
/// sum is least at the geometric mean. The radix-8 code takes powers of two,
/// and the wider of the two neighbours is the wrong side of the minimum, so
/// round down. Traces of under 64 cells have no shape to choose.
fn balanced_row_len(poly_size: usize, cols: usize, cw: usize, comb: usize) -> usize {
    if poly_size < 64 {
        return poly_size;
    }
    let ideal = (NUM_COLUMN_OPENINGS * poly_size * cols.max(1) * cw) / comb;
    let floor = 1 << ideal.isqrt().max(1).ilog2();
    floor.clamp(64, poly_size.min(MAX_SAFE_ROW_LEN))
}

/// [[balanced_row_len]] at the i64 tier's widths, for the shape test.
#[cfg(test)]
pub fn balanced_row_len_for_test(poly_size: usize, cols: usize) -> usize {
    balanced_row_len(
        poly_size,
        cols,
        std::mem::size_of::<i128>(),
        std::mem::size_of::<CombR>(),
    )
}
