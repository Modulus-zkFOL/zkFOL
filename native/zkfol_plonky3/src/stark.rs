//! Proofs, and the bytes they travel as.

use std::fmt::Debug;

use p3_air::symbolic::SymbolicExpressionExt;
use p3_air::Air;
use p3_batch_stark::folder::{
    ProverConstraintFolderWithLookups, VerifierConstraintFolderWithLookups,
};
use p3_batch_stark::{
    prove_batch, verify_batch, BatchProof, BatchVerificationError, CommonData, ProverData,
    ProverOnlyData, StarkInstance, VerificationError,
};
use p3_challenger::GrindingChallenger;
use p3_commit::Pcs;
use p3_field::{Algebra, PrimeField64, TwoAdicField};
use p3_uni_stark::{Domain, PcsError, PcsProverError, Val};
use rand::rngs::StdRng;
use zkfol_field::layout::Layout;
use zkfol_field::{Refusal, Spec, Statement};

use crate::air::ZkfolAir;
use crate::config::Suite;
use crate::security::Setup;
use crate::trace;

/// A statement with everything both sides derive from it: ready to prove, or to verify.
pub struct Stark<'a, S: Suite> {
    spec: &'a Spec,
    pub layout: Layout,
    longest: usize,
    config: S,
    data: ProverData<S>,
}

impl<'a, S> Stark<'a, S>
where
    S: Suite<Challenger: GrindingChallenger<Witness = Val<S>>> + Sync,
    S::Pcs: Pcs<S::Challenge, S::Challenger, ProverData: Sync, Commitment: Sync> + Sync,
    Val<S>: PrimeField64 + TwoAdicField,
    Domain<S>: Send + Sync,
    PcsProverError<S>: Debug + Send,
    PcsError<S>: Debug,
    SymbolicExpressionExt<Val<S>, S::Challenge>: Algebra<S::Challenge>,
    for<'b, 'c> ZkfolAir<'b>: Air<ProverConstraintFolderWithLookups<'c, S>>
        + Air<VerifierConstraintFolderWithLookups<'c, S>>,
{
    pub fn new(statement: &'a Statement, rng: StdRng) -> Result<Self, Refusal> {
        let Setup { layout, fri, lookups, longest } = Setup::<S>::new(statement)?;
        let data = ProverData {
            common: CommonData::new(None, vec![lookups]),
            prover_only: ProverOnlyData::empty(),
        };
        let config = S::new(fri, &statement.digest, rng);
        Ok(Stark { spec: &statement.spec, layout, longest, config, data })
    }

    fn air(&self) -> ZkfolAir<'_> {
        ZkfolAir { spec: self.spec, layout: &self.layout }
    }

    /// Prove `columns`, the whole committed trace, without asking whether it keeps the
    /// statement's rules. If it does not, what comes out does not verify.
    pub fn prove(&self, columns: &[Vec<i64>]) -> Result<Vec<u8>, Refusal> {
        let trace = trace::matrix(columns);
        let instance = StarkInstance { air: &self.air(), trace: &trace, public_values: vec![] };
        let proof = prove_batch(&self.config, &[instance], &self.data)
            .map_err(|error| Refusal::Stopped { said: format!("{error:?}") })?;
        written(&proof)
    }

    pub fn verify(&self, bytes: &[u8]) -> Result<(), Refusal> {
        // Reading takes memory in proportion to the bytes, so there is a limit to them.
        if bytes.len() > self.longest {
            return Err(Refusal::NotAProof);
        }
        let proof: BatchProof<S> = postcard::from_bytes(bytes).map_err(|_| Refusal::NotAProof)?;
        // One proof has one spelling, so its bytes cannot be changed and still verify.
        if written(&proof)? != bytes {
            return Err(Refusal::NotAProof);
        }
        // The statement fixes the trace's height. At twice that height every periodic column
        // repeats, and two halves could cover for each other in a lookup.
        let height = self.layout.height.ilog2() as usize + self.config.is_zk();
        if proof.degree_bits != [height] {
            return Err(Refusal::OtherHeight);
        }
        verify_batch(&self.config, &[self.air()], &proof, &[vec![]], &self.data.common)
            .map_err(|error| Refusal::Rejected { step: step(&error) })
    }
}

fn written<S: Suite>(proof: &BatchProof<S>) -> Result<Vec<u8>, Refusal> {
    postcard::to_allocvec(proof).map_err(|error| Refusal::Stopped { said: error.to_string() })
}

/// The part of the verifier that refused.
fn step<E: Debug>(error: &BatchVerificationError<E>) -> &'static str {
    match error {
        BatchVerificationError::Verification(error) => match error {
            VerificationError::OodEvaluationMismatch { .. } => "the constraints",
            VerificationError::InvalidOpeningArgument(_) => "the openings",
            _ => "the shape",
        },
        BatchVerificationError::Lookup(_) => "the lookups",
        BatchVerificationError::Transcript(_) => "the transcript",
        _ => "the parameters",
    }
}
