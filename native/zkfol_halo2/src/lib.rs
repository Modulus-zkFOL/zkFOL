//! zkFOL statements proved on halo2, over the scalars of the curve Pallas.
//!
//! [`prove`] takes the compiler's statement, the `ZKFS` bytes of `Zkfol.Uair.Wire`, and its
//! witness. It returns the statement a verifier needs, the `ZKFP` bytes of `zkfol_field`,
//! and a proof. [`verify`] takes those two and nothing else.
//!
//! What a proof that verifies establishes is what it does on every prover over a field: there
//! is a trace of whole numbers that keeps every rule of the compiler's statement over the
//! integers, with the public columns the statement gives. halo2 proves it with inner product
//! commitments and no trusted setup. Its proofs are the smallest here, two kilobytes for a
//! contract's rule, and take the longest to make.
//!
//! # Security
//!
//! A forger would have to find a discrete logarithm on Pallas, which is believed to take 2^126
//! steps and would fall to a quantum computer. What the protocol leaves to chance beside that
//! is under 2^-200. So the level is 126 bits for every statement, and none higher is taken.
//!
//! # Privacy
//!
//! halo2 blinds every column it commits to, and every opening, for each proof anew. A proof
//! without [`Options::private`] is blinded too, but its bounds follow its witness, and they
//! are in the statement. With it, they follow from the rest of the statement.
//!
//! # Limits
//!
//! A circuit has at most 2^14 rows, room for a trace of 2^13. A computed index can read from a
//! trace of 2^8 rows at the most, since every row of it takes a column, and a multiset claim
//! holds at most 64 values. [`Refusal::TooLarge`] says so, and when a statement would take a
//! verifier more than seconds or a prover more than gigabytes.
//!
//! The curve points that columns are committed with are found when a process first needs so
//! many of them, which takes two seconds for the largest circuit and a hundredth of that for
//! a contract's rule.

use std::fmt::Debug;
use std::sync::{Arc, OnceLock};

use halo2_proofs::pasta::group::ff::PrimeField;
use halo2_proofs::pasta::pallas;
use halo2_proofs::plonk::{
    create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier, VerifyingKey,
};
use halo2_proofs::poly::commitment::Params;
use halo2_proofs::transcript::{Blake2bRead, Blake2bWrite, Challenge255, Transcript};
use rand::rngs::{StdRng, SysRng};
use rand::SeedableRng;
use zkfol_field::{caught, stated, Proved, Prover, Statement};
pub use zkfol_field::{Field, Options, Refusal};

use crate::circuit::Rules;
use crate::layout::{Layout, MOST_DOUBLINGS};

mod circuit;
mod layout;
mod nif;
#[cfg(test)]
mod tests;

type Curve = pallas::Affine;
type F = pallas::Scalar;

/// What a discrete logarithm on Pallas is believed to cost, in bits.
const SECURITY: u8 = 126;

/// Prove that a trace with `spec`'s public columns and these `witness` columns, the ones
/// after them in order, keeps the rules of `spec`, and return the statement and the proof.
///
/// A witness that breaks a rule is refused by the rule, and a statement that cannot be
/// proved here, or not at the security asked for, is refused before any proving.
pub fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved {
    caught(|| {
        let (bytes, statement, cells) = stated(Prover::Halo2, spec, witness, options)?;
        let proof = Snark::new(&statement)?.prove(&cells)?;
        Ok((bytes, proof))
    })
}

/// Accept `proof` if it establishes `statement`, and otherwise say why not.
pub fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
    caught(|| Snark::new(&Statement::read_for(Prover::Halo2, statement)?)?.verify(proof))
}

/// A statement's circuit with the key to check it: ready to prove, or to verify.
struct Snark {
    layout: Arc<Layout>,
    params: &'static Params<Curve>,
    key: VerifyingKey<Curve>,
    digest: [u8; 32],
}

impl Snark {
    fn new(statement: &Statement) -> Result<Snark, Refusal> {
        let bits = statement.options.security;
        if bits > SECURITY {
            return Err(Refusal::SecurityOutOfReach { bits, reached: SECURITY });
        }
        let layout = Layout::new(statement)?;
        Rules::lay(&layout);
        let params = params(layout.doublings);
        let blank = Rules { layout: layout.clone(), cells: None };
        let key = keygen_vk(params, &blank).map_err(stopped)?;
        Ok(Snark { layout, params, key, digest: statement.digest })
    }

    /// Prove `cells`, the whole trace, without asking whether it keeps the rules.
    fn prove(&self, cells: &[Vec<i64>]) -> Result<Vec<u8>, Refusal> {
        // What blinds a proof comes from the system, for each proof anew.
        let rng = StdRng::try_from_rng(&mut SysRng).map_err(stopped)?;
        let circuit = Rules { layout: self.layout.clone(), cells: Some(cells) };
        let key = keygen_pk(self.params, self.key.clone(), &circuit).map_err(stopped)?;
        let mut transcript = Blake2bWrite::<_, Curve, Challenge255<_>>::init(Vec::new());
        self.bind(&mut transcript);
        let public = self.public();
        let public: Vec<&[F]> = public.iter().map(Vec::as_slice).collect();
        create_proof(self.params, &key, &[circuit], &[&public], rng, &mut transcript)
            .map_err(stopped)?;
        Ok(transcript.finalize())
    }

    fn verify(&self, mut proof: &[u8]) -> Result<(), Refusal> {
        let mut transcript = Blake2bRead::<_, Curve, Challenge255<_>>::init(&mut proof);
        self.bind(&mut transcript);
        let public = self.public();
        let public: Vec<&[F]> = public.iter().map(Vec::as_slice).collect();
        let strategy = SingleVerifier::new(self.params);
        verify_proof(self.params, &self.key, strategy, &[&public], &mut transcript)
            .map_err(|_| Refusal::Rejected { step: "the openings" })?;
        // One proof has one spelling, and nothing after it.
        if proof.is_empty() {
            Ok(())
        } else {
            Err(Refusal::NotAProof)
        }
    }

    /// The public columns, as both sides have them from the statement.
    fn public(&self) -> Vec<Vec<F>> {
        let element = |&cell: &i64| circuit::element(cell);
        self.layout.spec.public.iter().map(|cells| cells.iter().map(element).collect()).collect()
    }

    /// Bind a transcript to every byte of the statement.
    fn bind<T: Transcript<Curve, Challenge255<Curve>>>(&self, transcript: &mut T) {
        let (high, low) = self.digest.split_at(16);
        for half in [high, low] {
            let half = u128::from_be_bytes(half.try_into().expect("half a digest"));
            transcript.common_scalar(F::from_u128(half)).expect("a hash takes what it is given");
        }
    }
}

/// The curve points that columns of `2^doublings` rows are committed with. They follow from a
/// hash and nobody chose them. They take a moment to find, so a process finds them once.
fn params(doublings: u32) -> &'static Params<Curve> {
    static FOUND: [OnceLock<Params<Curve>>; 1 + MOST_DOUBLINGS as usize] =
        [const { OnceLock::new() }; _];
    FOUND[doublings as usize].get_or_init(|| Params::new(doublings))
}

fn stopped(error: impl Debug) -> Refusal {
    Refusal::Stopped { said: format!("{error:?}") }
}
