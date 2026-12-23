//! Proofs, and the bytes they travel as.

use std::collections::BTreeSet;

use num_traits::{One, Zero};
use rayon::prelude::*;
use stwo::core::air::Components;
use stwo::core::channel::{Blake2sChannel, Channel, MerkleChannel};
use stwo::core::circle::CirclePoint;
use stwo::core::fields::m31::{BaseField, P};
use stwo::core::fields::qm31::{SecureField, SECURE_EXTENSION_DEGREE};
use stwo::core::pcs::{CommitmentSchemeVerifier, PcsConfig};
use stwo::core::poly::circle::CanonicCoset;
use stwo::core::poly::line::LinePoly;
use stwo::core::proof::StarkProof;
use stwo::core::utils::{bit_reverse_index, coset_index_to_circle_domain_index};
use stwo::core::vcs_lifted::blake2_merkle::{Blake2sMerkleChannel, Blake2sMerkleHasher};
use stwo::core::verifier::{verify, VerificationError, PREPROCESSED_TRACE_IDX};
use stwo::prover::backend::simd::column::BaseColumn;
use stwo::prover::backend::simd::m31::{LOG_N_LANES, N_LANES};
use stwo::prover::backend::simd::qm31::PackedSecureField;
use stwo::prover::backend::simd::SimdBackend;
use stwo::prover::poly::circle::{CircleEvaluation, PolyOps};
use stwo::prover::poly::twiddles::TwiddleTree;
use stwo::prover::poly::BitReversedOrder;
use stwo::prover::{prove, CommitmentSchemeProver};
use stwo_constraint_framework::preprocessed_columns::PreProcessedColumnId;
use stwo_constraint_framework::{
    FrameworkComponent, LogupTraceGenerator, Relation, TraceLocationAllocator,
};
use zkfol_field::layout::{Layout, Periodic, MOST_COLUMNS};
use zkfol_field::{limited, Refusal, Statement};

use crate::air::{element, Component, Expr, Messages, Rules};
use crate::security;

type Column = CircleEvaluation<SimdBackend, BaseField, BitReversedOrder>;
pub type Proof = StarkProof<Blake2sMerkleHasher>;
pub type Checked<'a> = FrameworkComponent<Component<'a>>;
pub type Scheme<'a> = CommitmentSchemeProver<'a, SimdBackend, Blake2sMerkleChannel>;

/// The fewest rows a trace has: the lanes of one packed cell.
pub const LEAST_ROWS: usize = 1 << LOG_N_LANES;

/// A statement with everything both sides derive from it: ready to prove, or to verify.
pub struct Stark {
    pub layout: Layout,
    pub rules: Rules,
    /// The periodic columns, each a whole trace high.
    known: Vec<Vec<BaseField>>,
    /// The columns read on the next row as well.
    nexts: BTreeSet<usize>,
    log_size: u32,
    config: PcsConfig,
    digest: [u8; 32],
    /// More bytes than an honest proof takes.
    longest: usize,
}

impl Stark {
    pub fn new(statement: &Statement) -> Result<Stark, Refusal> {
        let spec = &statement.spec;
        let layout = Layout::new(statement, LEAST_ROWS)?;
        let rules = Rules::new(spec, &layout);
        // The factors that the rules commit are columns too.
        limited("columns", layout.width + rules.factors.len(), MOST_COLUMNS)?;
        let (config, longest) =
            security::config(&shape(&layout, &rules), statement.options.security)?;
        let active = layout.gate.is_none().then_some(Periodic::Rows(0..spec.rows() - 1));
        let known = layout.periodic.iter().chain(&active).map(|periodic| {
            let column = periodic.column(spec, layout.height, element);
            column.iter().copied().cycle().take(layout.height).collect()
        });
        Ok(Stark {
            known: known.collect(),
            nexts: layout.nexts(),
            log_size: layout.height.ilog2(),
            rules,
            layout,
            config,
            digest: statement.digest,
            longest,
        })
    }

    /// The committed trace for the layout's `columns`: those, and the factors the rules commit.
    pub fn trace(&self, columns: &[Vec<i64>]) -> Vec<Vec<BaseField>> {
        let cell = |&cell: &i64| element(cell.into());
        let mut trace: Vec<Vec<BaseField>> =
            columns.iter().map(|column| column.iter().map(cell).collect()).collect();
        for factor in &self.rules.factors {
            let column = (0..self.layout.height).map(|row| self.value(factor, &trace, row));
            trace.push(column.collect());
        }
        trace
    }

    fn value(&self, expr: &Expr, trace: &[Vec<BaseField>], row: usize) -> BaseField {
        expr.value(&|leaf: &Expr| match *leaf {
            Expr::Cell(column) => trace[column][row],
            Expr::Next(column) => trace[column][(row + 1) % self.layout.height],
            Expr::Known(column) => self.known[column][row],
            Expr::Number(number) => element(number.into()),
            _ => unreachable!("not a leaf"),
        })
    }

    pub fn prove(&self, trace: &[Vec<BaseField>]) -> Result<Vec<u8>, Refusal> {
        self.committed(trace, |component, channel, scheme| {
            prove(&[component], channel, scheme)
                .map_err(|error| Refusal::Stopped { said: error.to_string() })
        })
    }

    /// Commit `trace`, and write the proof that `finish` makes of it.
    pub fn committed(
        &self,
        trace: &[Vec<BaseField>],
        finish: impl FnOnce(&Checked<'_>, &mut Blake2sChannel, Scheme<'_>) -> Result<Proof, Refusal>,
    ) -> Result<Vec<u8>, Refusal> {
        let twiddles = twiddles(self.log_size + 1 + self.config.fri_params.log_blowup_factor);
        let mut channel = self.channel();
        let mut scheme = CommitmentSchemeProver::new(self.config, &twiddles);
        // The constraints are evaluated past the committed domain where the code is short.
        scheme.set_store_polynomials_coefficients();
        commit(&mut scheme, &mut channel, self.known.iter().map(|column| laid(column)));
        commit(&mut scheme, &mut channel, trace.iter().map(|column| laid(column)));
        let drawn = Messages::draw(&mut channel);
        commit(&mut scheme, &mut channel, self.sums(trace, &drawn));
        written(&finish(&self.component(drawn), &mut channel, scheme)?)
    }

    pub fn verify(&self, bytes: &[u8]) -> Result<(), Refusal> {
        // Reading takes memory in proportion to the bytes, so there is a limit to them.
        if bytes.len() > self.longest {
            return Err(Refusal::NotAProof);
        }
        let proof: Proof = postcard::from_bytes(bytes).map_err(|_| Refusal::NotAProof)?;
        // One proof has one spelling, so its bytes cannot be changed and still verify.
        if written(&proof)? != bytes || proof.config != self.config || !reduced(&proof) {
            return Err(Refusal::NotAProof);
        }
        let [known, trace, sums, constraints] = proof.commitments[..] else {
            return Err(Refusal::NotAProof);
        };
        let mut channel = self.channel();
        let mut scheme = CommitmentSchemeVerifier::<Blake2sMerkleChannel>::new(self.config);
        let columns = |count| vec![self.log_size; count];
        scheme.commit(known, &columns(self.known.len()), &mut channel);
        let committed = self.layout.width + self.rules.factors.len();
        scheme.commit(trace, &columns(committed), &mut channel);
        let drawn = Messages::draw(&mut channel);
        // The sum of every two messages is a column of four.
        scheme.commit(sums, &columns(4 * self.rules.messages.len().div_ceil(2)), &mut channel);
        let component = self.component(drawn);
        if !self.shaped(&component, &proof) {
            return Err(Refusal::NotAProof);
        }
        // The point that Stwo opens every column at, drawn as it draws it.
        let mut ahead = channel.clone();
        ahead.draw_secure_felt();
        Blake2sMerkleChannel::mix_hash(&mut ahead, constraints);
        ahead.mix_u64(proof.oods_proof_of_work);
        let point = CirclePoint::<SecureField>::get_random_point(&mut ahead);
        // The columns that the statement gives have the values there that it gives them,
        // whatever the prover committed for them.
        let twiddles = twiddles(self.log_size);
        let value = |column: &Vec<BaseField>| {
            laid(column).interpolate_with_twiddles(&twiddles).eval_at_point(point)
        };
        let opened = proof.sampled_values[PREPROCESSED_TRACE_IDX].iter().flatten();
        if !self.known.iter().map(value).eq(opened.copied()) {
            return Err(Refusal::Rejected { step: "the statement's columns" });
        }
        verify(&[&component], &mut channel, &mut scheme, proof)
            .map_err(|error| Refusal::Rejected { step: step(&error) })
    }

    fn channel(&self) -> Blake2sChannel {
        let mut channel = Blake2sChannel::default();
        let (words, _none) = self.digest.as_chunks();
        let words: Vec<u32> = words.iter().map(|&word| u32::from_be_bytes(word)).collect();
        channel.mix_u32s(&words);
        self.config.fri_params.mix_into(&mut channel);
        channel
    }

    /// Whether `proof` opens what `component` asks for and nothing else, and says of its last
    /// polynomial how long it is. Stwo reads a proof without asking.
    fn shaped(&self, component: &Checked<'_>, proof: &Proof) -> bool {
        let components =
            Components { components: vec![component], n_preprocessed_columns: self.known.len() };
        let point = CirclePoint::zero();
        let mut asked = components.mask_points(point, self.log_size, false);
        asked.push(vec![vec![point]; 2 * SECURE_EXTENSION_DEGREE]);
        let queried = &proof.queried_values;
        let of_a_length = |tree: &Vec<Vec<BaseField>>| {
            tree.iter().all(|column| column.len() == queried[0][0].len())
        };
        counts(&proof.sampled_values) == counts(&asked)
            && queried.iter().map(Vec::len).eq(asked.iter().map(Vec::len))
            && queried.iter().all(of_a_length)
            && proof.decommitments.len() == asked.len()
            && matches!(proof.fri_proof.last_layer_poly[..], [only]
                if proof.fri_proof.last_layer_poly == LinePoly::new(vec![only]))
    }

    /// The rules against the challenges. Every message stays in this one trace, so what is sent
    /// less what is received is zero, and there is no other sum to claim.
    fn component(&self, drawn: Messages) -> Checked<'_> {
        let id = |k| PreProcessedColumnId { id: format!("{k}") };
        let known: Vec<PreProcessedColumnId> = (0..self.known.len()).map(id).collect();
        let mut places = TraceLocationAllocator::new_with_preprocessed_columns(&known);
        let rules = Component {
            rules: &self.rules,
            known,
            nexts: &self.nexts,
            log_size: self.log_size,
            drawn,
        };
        FrameworkComponent::new(&mut places, rules, SecureField::zero())
    }

    /// The running sums of the messages, two to a column, as the constraints have them.
    fn sums(&self, trace: &[Vec<BaseField>], drawn: &Messages) -> Vec<Column> {
        let mut sums = LogupTraceGenerator::new(self.log_size);
        for pair in self.rules.messages.chunks(2) {
            let fraction = |row| {
                let parts = pair.iter().map(|message| {
                    let at = |expr| self.value(expr, trace, row);
                    let values: Vec<BaseField> = message.values.iter().map(at).collect();
                    let below: SecureField = drawn.combine(&values);
                    (SecureField::from(at(&message.times)), below)
                });
                parts
                    .reduce(|(a, b), (c, d)| (a * d + c * b, b * d))
                    .expect("a pair has a message")
            };
            let fractions: Vec<(SecureField, SecureField)> =
                (0..self.layout.height).into_par_iter().map(fraction).collect();
            let mut above = vec![SecureField::zero(); fractions.len()];
            let mut below = vec![SecureField::one(); fractions.len()];
            for (row, fraction) in fractions.into_iter().enumerate() {
                let place = placed(row, self.log_size);
                (above[place], below[place]) = fraction;
            }
            let mut column = sums.new_col();
            let lanes = above.as_chunks::<N_LANES>().0.iter().zip(below.as_chunks().0);
            for (k, (&above, &below)) in lanes.enumerate() {
                let packed = PackedSecureField::from_array;
                column.write_frac(k, packed(above), packed(below));
            }
            column.finalize_col();
        }
        sums.finalize_last().0
    }
}

/// What Stwo's parameters depend on.
pub fn shape(layout: &Layout, rules: &Rules) -> security::Shape {
    let known = layout.periodic.len() + usize::from(layout.gate.is_none());
    let committed = layout.width + rules.factors.len();
    let pairs = rules.messages.len().div_ceil(2);
    // A sum takes four columns, the last one is opened a row back too, and the constraints
    // take eight.
    let (columns, twice) = (known + committed + 4 * pairs + 8, layout.nexts().len() + 4);
    security::Shape {
        log_height: layout.height.ilog2(),
        constraints: rules.zeros.len() + pairs,
        messages: rules.messages.len(),
        columns,
        terms: columns + 2 * twice,
    }
}

/// Whether every number that `proof` gives is below the field's modulus. Stwo reads any other
/// as an element too, and does not compute rightly with it.
fn reduced(proof: &Proof) -> bool {
    let fri = &proof.fri_proof;
    let layers = std::iter::once(&fri.first_layer).chain(&fri.inner_layers);
    let opened = proof.sampled_values.iter().flatten().flatten();
    let folded = layers.flat_map(|layer| &layer.fri_witness).chain(&fri.last_layer_poly[..]);
    let numbers = opened.chain(folded).flat_map(|element| element.to_m31_array());
    let queried = proof.queried_values.iter().flatten().flatten().copied();
    numbers.chain(queried).all(|number| number.0 < P)
}

/// How many cells each column of each tree has.
fn counts<T>(trees: &[Vec<Vec<T>>]) -> Vec<Vec<usize>> {
    trees.iter().map(|tree| tree.iter().map(Vec::len).collect()).collect()
}

fn twiddles(log_size: u32) -> TwiddleTree<SimdBackend> {
    SimdBackend::precompute_twiddles(CanonicCoset::new(log_size).circle_domain().half_coset)
}

fn commit(
    scheme: &mut Scheme<'_>,
    channel: &mut Blake2sChannel,
    columns: impl IntoIterator<Item = Column>,
) {
    let mut tree = scheme.tree_builder();
    tree.extend_evals(columns.into_iter().collect::<Vec<_>>());
    tree.commit(channel);
}

/// Where Stwo keeps a row: it orders them around a circle, and then by their bits reversed.
fn placed(row: usize, log_size: u32) -> usize {
    bit_reverse_index(coset_index_to_circle_domain_index(row, log_size), log_size)
}

fn laid(column: &[BaseField]) -> Column {
    let log_size = column.len().ilog2();
    let mut cells = vec![BaseField::zero(); column.len()];
    column.iter().enumerate().for_each(|(row, &cell)| cells[placed(row, log_size)] = cell);
    CircleEvaluation::new(
        CanonicCoset::new(log_size).circle_domain(),
        BaseColumn::from_iter(cells),
    )
}

fn written(proof: &Proof) -> Result<Vec<u8>, Refusal> {
    postcard::to_allocvec(proof).map_err(|error| Refusal::Stopped { said: error.to_string() })
}

/// The part of the verifier that refused.
fn step(error: &VerificationError) -> &'static str {
    match error {
        VerificationError::OodsNotMatching => "the constraints",
        VerificationError::Fri(_) | VerificationError::Merkle(_) => "the openings",
        VerificationError::ProofOfWork | VerificationError::OodsProofOfWork => {
            "the proof of work"
        }
        _ => "the shape",
    }
}
