//! Honest proofs verify, and nothing else does.

use stwo::core::channel::{Blake2sChannel, Channel};
use stwo::core::circle::CirclePoint;
use stwo::core::fields::m31::{M31, P};
use stwo::core::fields::qm31::{SecureField, SECURE_EXTENSION_DEGREE};
use stwo::core::proof::StarkProof;
use stwo::core::proof_of_work::{GrindOps, OODS_POW_BITS};
use stwo::core::verifier::PREPROCESSED_TRACE_IDX;
use stwo::prover::backend::simd::SimdBackend;
use stwo::prover::{ComponentProver, ComponentProvers};
use zkfol_field::layout::{Down, Layout};

use super::*;
use crate::stark::{shape, Checked, Proof, Scheme};

#[path = "../../zkfol_field/tests/support/suite.rs"]
mod suite;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;
use suite::Tested;

struct Stwo;

impl Tested for Stwo {
    const PROVER: Prover = Prover::Stwo;
    const COPIES: bool = true;

    fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved {
        prove(spec, witness, options)
    }

    fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
        verify(statement, proof)
    }

    fn verdict(
        statement: &[u8],
        cells: &[Vec<i64>],
        claims: &[(usize, usize, i64)],
    ) -> Result<(), Refusal> {
        tampered(statement, cells, |layout, columns| {
            for &(shift, row, value) in claims {
                let Down::Copy(column) = layout.downs[shift] else { unreachable!() };
                columns[column][row] = value;
            }
        })
    }
}

/// The verdict on a proof of `cells` against `statement`, `tamper` having had the columns last.
fn tampered(
    statement: &[u8],
    cells: &[Vec<i64>],
    tamper: impl Fn(&Layout, &mut Vec<Vec<i64>>),
) -> Result<(), Refusal> {
    let read = Statement::read(statement)?;
    let stark = Stark::new(&read)?;
    let mut columns = columns(&stark.layout, cells);
    tamper(&stark.layout, &mut columns);
    let proof = stark.committed(&stark.trace(&columns), unchecked)?;
    verify(statement, &proof)
}

/// What Stwo's own prover does, but for its check at the end that the constraints hold.
fn unchecked(
    component: &Checked<'_>,
    channel: &mut Blake2sChannel,
    mut scheme: Scheme<'_>,
) -> Result<Proof, Refusal> {
    let known = scheme.trees[PREPROCESSED_TRACE_IDX].polynomials.len();
    let components: Vec<&dyn ComponentProver<SimdBackend>> = vec![component];
    let components = ComponentProvers { components, n_preprocessed_columns: known };
    let blowup = scheme.config.fri_params.log_blowup_factor;
    let drawn = channel.draw_secure_felt();
    let sum = components.compute_composition_polynomial(
        drawn,
        &scheme.trace(),
        scheme.twiddles,
        blowup,
    );
    let mut tree = scheme.tree_builder();
    let (left, right) = sum.split_at_mid();
    tree.extend_polys(left.into_coordinate_polys());
    tree.extend_polys(right.into_coordinate_polys());
    tree.commit(channel);
    let work = <SimdBackend as GrindOps<Blake2sChannel>>::grind(channel, OODS_POW_BITS);
    channel.mix_u64(work);
    let point = CirclePoint::<SecureField>::get_random_point(channel);
    let height = scheme.trees.last().unwrap().commitment.layers.len() as u32 - 1;
    let mut points = components.components().mask_points(point, height - blowup, false);
    points.push(vec![vec![point]; 2 * SECURE_EXTENSION_DEGREE]);
    Ok(StarkProof(scheme.prove_values(points, channel, work).proof))
}

#[test]
fn honest_statements_prove_and_verify() {
    suite::honest_statements_prove_and_verify::<Stwo>();
}

#[test]
fn a_false_witness_is_refused_before_it_is_proved() {
    suite::a_false_witness_is_refused_before_it_is_proved::<Stwo>();
}

#[test]
fn the_verifier_refuses_every_forged_trace() {
    assert_eq!(suite::the_verifier_refuses_every_forged_trace::<Stwo>(), 18);
}

#[test]
fn the_verifier_agrees_with_the_integers() {
    suite::the_verifier_agrees_with_the_integers::<Stwo>();
}

#[test]
fn a_column_is_held_to_its_bound() {
    suite::a_column_is_held_to_its_bound::<Stwo>();
}

#[test]
fn a_proof_is_of_one_statement() {
    suite::a_proof_is_of_one_statement::<Stwo>();
}

#[test]
fn a_changed_proof_is_refused() {
    suite::a_changed_proof_is_refused::<Stwo>(200);
}

/// Stwo asks none of this before it computes with a proof, and accepts the last of them.
#[test]
fn a_proof_is_of_reduced_numbers_and_of_one_shape() {
    let machine = support::fixture("regs_mod_1000");
    let options = suite::options::<Stwo>().next().unwrap();
    let (statement, bytes) = prove(&machine.spec, machine.witness(), &options).unwrap();
    assert_eq!(verify(&statement, &bytes), Ok(()));
    let honest = || -> Proof { postcard::from_bytes(&bytes).unwrap() };
    // An opening is a term of the sum that the parameters are for, and two of a column are three.
    let stark = Stark::new(&Statement::read(&statement).unwrap()).unwrap();
    let terms = honest().sampled_values.iter().flatten().map(|column| 2 * column.len() - 1).sum();
    assert_eq!(shape(&stark.layout, &stark.rules).terms, terms);
    let past = |number: &mut M31| number.0 += P;
    type Change<'a> = (&'a str, &'a dyn Fn(&mut Proof));
    let changes: [Change; 9] = [
        ("an opening past the modulus", &|proof| past(&mut proof.sampled_values[1][0][0].0 .0)),
        ("a cell past the modulus", &|proof| past(&mut proof.queried_values[1][0][0])),
        ("a first fold past the modulus", &|proof| {
            past(&mut proof.fri_proof.first_layer.fri_witness[0].1 .1)
        }),
        ("a later fold past the modulus", &|proof| {
            past(&mut proof.fri_proof.inner_layers[0].fri_witness[0].0 .1)
        }),
        ("an opening more", &|proof| {
            let first = proof.sampled_values[1][0][0];
            proof.sampled_values[1][0].push(first);
        }),
        ("a column more", &|proof| {
            let first = proof.sampled_values[2][0].clone();
            proof.sampled_values[2].push(first);
        }),
        ("a query more", &|proof| {
            let first = proof.queried_values[1][0][0];
            proof.queried_values[1][0].push(first);
        }),
        ("a queried column less", &|proof| {
            proof.queried_values[1].pop();
        }),
        ("a tree less", &|proof| {
            proof.decommitments.pop();
        }),
    ];
    for (name, change) in changes {
        let mut proof = honest();
        change(&mut proof);
        let changed = postcard::to_allocvec(&proof).unwrap();
        assert_eq!(verify(&statement, &changed), Err(Refusal::NotAProof), "{name}");
    }

    // The length of the last polynomial, which stands before a proof of work and an empty list.
    let after = (honest().fri_proof.proof_of_work, Vec::<u64>::new());
    let at = bytes.len() - postcard::to_allocvec(&after).unwrap().len() - 1;
    let mut changed = bytes.clone();
    assert_eq!(std::mem::replace(&mut changed[at], 64), 0);
    assert_eq!(verify(&statement, &changed), Err(Refusal::NotAProof));
}
