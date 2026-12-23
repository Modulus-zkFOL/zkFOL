//! Honest proofs verify, and nothing else does.
//!
//! halo2's prover refuses a cell that its lookup table does not hold, so there is no proof of
//! such a trace to give the verifier. The verdict there is that of halo2's own checker, on the
//! constraints that the verifier's key is made of.

use halo2_proofs::dev::MockProver;
use zkfol_field::{Bound, Op};

use super::*;

#[path = "../../zkfol_field/tests/support/suite.rs"]
mod suite;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;
use suite::Tested;

struct Halo2;

impl Tested for Halo2 {
    const PROVER: Prover = Prover::Halo2;
    // A shift is its source, read further on.
    const COPIES: bool = false;

    fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved {
        prove(spec, witness, options)
    }

    fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal> {
        verify(statement, proof)
    }

    fn verdict(
        statement: &[u8],
        cells: &[Vec<i64>],
        _claims: &[(usize, usize, i64)],
    ) -> Result<(), Refusal> {
        let snark = Snark::new(&Statement::read(statement)?)?;
        let holds = checked(&snark, cells);
        match snark.prove(cells) {
            Ok(proof) => {
                let said = snark.verify(&proof);
                assert_eq!(said.is_ok(), holds, "the verifier and the checker disagree");
                said.map_err(|_| Refusal::Rejected { step: "the constraints" })
            }
            Err(_) if !holds => Err(Refusal::Rejected { step: "the lookups" }),
            Err(refusal) => panic!("no proof of a trace that keeps every rule: {refusal}"),
        }
    }

    // A proof for each would take minutes.
    fn holds(statement: &[u8], cells: &[Vec<i64>]) -> bool {
        checked(&Snark::new(&Statement::read(statement).unwrap()).unwrap(), cells)
    }
}

/// What halo2's own checker says of `cells`, on the constraints of the verifier's key.
fn checked(snark: &Snark, cells: &[Vec<i64>]) -> bool {
    let circuit = Rules { layout: snark.layout.clone(), cells: Some(cells) };
    let checker = MockProver::run(snark.layout.doublings, &circuit, snark.public()).unwrap();
    checker.verify().is_ok()
}

#[test]
fn honest_statements_prove_and_verify() {
    suite::honest_statements_prove_and_verify::<Halo2>();
}

#[test]
fn a_false_witness_is_refused_before_it_is_proved() {
    suite::a_false_witness_is_refused_before_it_is_proved::<Halo2>();
}

#[test]
fn the_verifier_refuses_every_forged_trace() {
    assert_eq!(suite::the_verifier_refuses_every_forged_trace::<Halo2>(), 44);
}

#[test]
fn the_verifier_agrees_with_the_integers() {
    suite::the_verifier_agrees_with_the_integers::<Halo2>();
}

#[test]
fn a_column_is_held_to_its_bound() {
    suite::a_column_is_held_to_its_bound::<Halo2>();
}

/// halo2 fills a table up from a row after it, so one that would take every row gets more.
#[test]
fn a_table_leaves_a_row() {
    let spec = support::one_constraint(7, &[Op::Const(0)]);
    let bounds: Vec<Bound> = (3..=9).map(Bound::Bits).collect();
    let options = suite::options::<Halo2>().next().unwrap();
    let statement = Statement::write(Prover::Halo2, &options, &bounds, &spec);
    assert_eq!(Halo2::verdict(&statement, &vec![vec![7; 2]; 7], &[]), Ok(()));
}

/// A verifier's work grows with the square of these, so there is a limit to each. A proof that
/// is well formed to its end would have it do all of that work.
#[test]
fn long_products_and_many_shifts_are_refused() {
    let refused = |spec: &[u8], what| {
        let options = suite::options::<Halo2>().next().unwrap();
        let statement = Statement::write(Prover::Halo2, &options, &[Bound::Bits(1)], spec);
        let said = verify(&statement, &[]).unwrap_err();
        assert!(matches!(said, Refusal::TooLarge { what: own, .. } if own == what), "{said}");
    };
    // Ten products of 500 cells, multiplied, so that they do not nest too deep.
    let one = [vec![Op::Up(0)], [Op::Up(0), Op::Mul].repeat(499)].concat();
    let product = [one.repeat(10), vec![Op::Mul; 9]].concat();
    refused(&support::one_constraint(1, &product), "cells in one product");

    let words = |words: [u32; 2]| words.map(u32::to_be_bytes).concat();
    let shifts: Vec<u8> = (1..=1025).flat_map(|amount| words([0, amount])).collect();
    let mut spec = support::one_constraint(1, &[Op::Down(0)]);
    spec[5..9].copy_from_slice(&11u32.to_be_bytes());
    spec[18..22].copy_from_slice(&1025u32.to_be_bytes());
    spec.splice(22..22, shifts);
    refused(&spec, "shifts of one column");
}

#[test]
fn a_proof_is_of_one_statement() {
    suite::a_proof_is_of_one_statement::<Halo2>();
}

#[test]
fn a_changed_proof_is_refused() {
    suite::a_changed_proof_is_refused::<Halo2>(40);
}

#[test]
fn security_out_of_reach_is_refused() {
    let machine = support::fixture("bounds_42");
    let asked = |security| {
        let options = Options { security, field: Field::Pallas, private: false };
        prove(&machine.spec, machine.witness(), &options).map(|_| ())
    };
    assert_eq!(asked(126), Ok(()));
    assert_eq!(asked(127), Err(Refusal::SecurityOutOfReach { bits: 127, reached: 126 }));
}
