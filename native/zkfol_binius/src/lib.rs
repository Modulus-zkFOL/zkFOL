//! zkFOL statements proved on Binius64, over words of 64 bits and the binary field of `2^128`
//! elements.
//!
//! [`prove`] takes the compiler's statement, the `ZKFS` bytes of `Zkfol.Uair.Wire`, and its
//! witness. It returns the statement a verifier needs, the `ZKFP` bytes of `zkfol_field`,
//! and a proof. [`verify`] takes those two and nothing else.
//!
//! What a proof that verifies establishes is what it does on every prover over a field: there
//! is a trace of whole numbers that keeps every rule of the compiler's statement over the
//! integers, with the public columns the statement gives.
//!
//! Binius64 proves two kinds of constraint on words: that a word is zero, and that one is the
//! bitwise and of two others, where each is an exclusive-or of words that may be shifted. Its
//! proof commits the words in a binary field, a bit to a bit. [`rules`] writes a statement's rules
//! so, its arithmetic modulo `2^64`, which the statement's bounds keep every factor of a
//! constraint from reaching as they keep it from a prime elsewhere. A column of zeros and ones
//! takes a bit to a cell, and the constraints on such columns alone are checked 64 rows at once.
//!
//! Binius64 has a form that hides a witness, which this crate does not use, so a private proof
//! is refused.
//!
//! # Limits
//!
//! A circuit has at most 2^19 words, 2^19 constraints of each kind and 2^22 terms in all their
//! operands, and the networks that put multisets and computed reads in order have at most 2^16
//! switches together: about 5,000 cells in one multiset, or one computed read on 2,048 rows.
//! [`Refusal::TooLarge`] says when a statement needs more, as far as can be told before its
//! circuit is written. So checking a proof takes at most about a hundred megabytes and under a
//! second, but for a statement that is itself megabytes long. The benchmark's recursion takes up
//! to 2^14 rows.
//!
//! At 100 bits a proof makes 148 queries of a code of rate a quarter. The other terms of the
//! count leave a statement room for no more than 106 bits on the largest circuit, and for more
//! on a smaller one.
//!
//! # The processor
//!
//! Products in the field take the carry-less product of x86-64 (PCLMULQDQ), which it has had
//! since 2010, and the crate is built for it there. A processor without it is refused.

use binius_alloc::BufferPool;
use binius_core::constraint_system::{InoutSegment, ValueVec};
use binius_core::word::Word;
use binius_field::Ghash128b as B128;
use binius_hash::StdHashSuite;
use binius_iop::basefold::compiler::BaseFoldVerifierCompiler;
use binius_iop::channel::size_tracking::SizeTrackingChannel;
use binius_iop_prover::basefold::compiler::BaseFoldProverCompiler;
use binius_math::ntt::{domain_context::GaoMateerPreExpanded, NeighborsLastMultiThread};
use binius_prover::{IOPProver, KeyCollection, OptimalPackedB128};
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::config::StdChallenger;
use binius_verifier::merkle_tree::BinaryMerkleTreeScheme;
use binius_verifier::signature::observe_message;
use binius_verifier::IOPVerifier;
use zkfol_field::{caught, stated, Proved, Prover, Statement};
pub use zkfol_field::{Field, Options, Refusal};

mod circuit;
mod network;
mod nif;
mod rules;
mod security;
#[cfg(test)]
mod tests;

type Suite = StdHashSuite;

/// Prove that a trace with `spec`'s public columns and these `witness` columns, the ones
/// after them in order, keeps the rules of `spec`, and return the statement and the proof.
///
/// A witness that breaks a rule is refused by the rule, and a statement that cannot be
/// proved here, or not at the security asked for, is refused before any proving.
pub fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved {
    caught(|| {
        let (bytes, statement, cells) = stated(Prover::Binius, spec, witness, options)?;
        let proof = Snark::new(&statement, Some(&cells))?.prove()?;
        Ok((bytes, proof))
    })
}

/// Accept `proof` if it establishes `statement`, and otherwise say why not.
pub fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
    caught(|| Snark::new(&Statement::read_for(Prover::Binius, statement)?, None)?.verify(proof))
}

/// A statement's circuit with what checks it: ready to prove, or to verify.
struct Snark {
    verifier: IOPVerifier,
    compiler: BaseFoldVerifierCompiler<B128>,
    /// What a prover commits.
    words: Option<Vec<Word>>,
    digest: [u8; 32],
}

impl Snark {
    /// The circuit of `statement`, and for a prover the words it commits for `cells`.
    fn new(statement: &Statement, cells: Option<&[Vec<i64>]>) -> Result<Snark, Refusal> {
        multiplies()?;
        let (cs, words) = rules::circuit(statement, cells)?.finish();
        cs.validate().map_err(stopped)?;
        let queries = security::queries(&cs, statement.options.security)?;
        let log_public = cs.log_public_words(InoutSegment::Public);
        let verifier = IOPVerifier::new(cs, log_public);
        let scheme = BinaryMerkleTreeScheme::<B128, Suite>::new();
        let schedule = verifier.oracle_schedule(false);
        let compiler = BaseFoldVerifierCompiler::new(&scheme, schedule, security::RATE, queries);
        Ok(Snark { verifier, compiler, words, digest: statement.digest })
    }

    /// Prove the words, without asking whether they keep the rules.
    fn prove(&self) -> Result<Vec<u8>, Refusal> {
        let cs = self.verifier.constraint_system();
        let words = self.words.as_deref().expect("a prover's words");
        let values = ValueVec::new_from_data(cs.n_const(), &cs.constants, words);
        let keys = KeyCollection::build(cs, InoutSegment::Public);
        let prover = IOPProver::new(self.verifier.clone(), keys);
        let domain = GaoMateerPreExpanded::generate(self.compiler.max_log_domain_size());
        let threads = binius_utils::rayon::current_num_threads().ilog2() as usize;
        let ntt = NeighborsLastMultiThread::new(domain, threads);
        let compiler: BaseFoldProverCompiler<OptimalPackedB128, _> =
            BaseFoldProverCompiler::from_verifier_compiler(&self.compiler, ntt);
        let pool = BufferPool::new();
        let mut transcript = ProverTranscript::new(StdChallenger::default());
        observe_message::<Suite, _>(&mut transcript.observe(), &self.digest);
        let mut channel = compiler
            .create_channel_without_zk_from_transcript::<Suite, StdChallenger, _, _>(
                &mut transcript,
                &pool,
            );
        prover
            .prove::<_, OptimalPackedB128, _>(&values, &mut channel, &&pool)
            .map_err(stopped)?;
        channel.finish();
        Ok(transcript.finalize())
    }

    fn verify(&self, proof: &[u8]) -> Result<(), Refusal> {
        if proof.len() != self.length() {
            return Err(Refusal::NotAProof);
        }
        let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof.to_vec());
        observe_message::<Suite, _>(&mut transcript.observe(), &self.digest);
        let mut channel = self
            .compiler
            .create_channel_from_transcript::<Suite, StdChallenger, _>(&mut transcript);
        let constraints = Refusal::Rejected { step: "the constraints" };
        self.verifier.verify_statement(&[], &mut channel).map_err(|_| constraints)?;
        channel.finish().map_err(|_| Refusal::Rejected { step: "the openings" })?;
        // One proof has one spelling, and nothing after it.
        transcript.finalize().map_err(|_| Refusal::NotAProof)
    }
}

impl Snark {
    /// How long every proof of the circuit is. The library writes one in one way, and its
    /// verifier counts the bytes when it runs on zeros, which keep every check.
    fn length(&self) -> usize {
        let scheme = BinaryMerkleTreeScheme::<B128, Suite>::new();
        let mut channel = self.compiler.create_channel(SizeTrackingChannel::new(&scheme));
        let unchecked = self.verifier.verify(&[], &mut channel).expect("zeros keep every check");
        drop(unchecked);
        channel.finish().expect("zeros keep every check").proof_size()
    }
}

/// Refuse a processor without the carry-less product the crate is built for. Asked of the
/// processor itself, since the usual macro answers yes for an instruction that is built in.
fn multiplies() -> Result<(), Refusal> {
    #[cfg(target_arch = "x86_64")]
    if std::arch::x86_64::__cpuid(1).ecx & 1 << 1 == 0 {
        let said = "this processor has no carry-less product (PCLMULQDQ)".into();
        return Err(Refusal::Stopped { said });
    }
    Ok(())
}

fn stopped(error: impl std::fmt::Debug) -> Refusal {
    Refusal::Stopped { said: format!("{error:?}") }
}
