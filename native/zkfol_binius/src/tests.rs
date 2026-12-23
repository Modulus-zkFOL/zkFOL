//! Honest proofs verify, and nothing else does.

use binius_core::constraint_system::{ConstraintSystem, ValueIndex};
use binius_utils::SerializeBytes;
use rand::RngExt;

use super::*;
use crate::circuit::{plain, Circuit};
use crate::network::permuted;

#[path = "../../zkfol_field/tests/support/suite.rs"]
mod suite;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;
use suite::Tested;

struct Binius;

impl Tested for Binius {
    const PROVER: Prover = Prover::Binius;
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
        let read = Statement::read(statement)?;
        // A bit holds a zero or a one, and no proof can claim another number of a Boolean column.
        let flags = read.bounds.iter().zip(cells);
        if flags
            .filter(|(bound, _)| **bound == zkfol_field::Bound::Bits(1))
            .any(|(_, cells)| cells.iter().any(|&cell| !(0..2).contains(&cell)))
        {
            return Err(Refusal::Rejected { step: "the constraints" });
        }
        let proof = Snark::new(&read, Some(cells))?.prove()?;
        verify(statement, &proof)
    }
}

#[test]
fn honest_statements_prove_and_verify() {
    suite::honest_statements_prove_and_verify::<Binius>();
}

#[test]
fn a_false_witness_is_refused_before_it_is_proved() {
    suite::a_false_witness_is_refused_before_it_is_proved::<Binius>();
}

#[test]
fn the_verifier_refuses_every_forged_trace() {
    assert_eq!(suite::the_verifier_refuses_every_forged_trace::<Binius>(), 22);
}

#[test]
fn the_verifier_agrees_with_the_integers() {
    suite::the_verifier_agrees_with_the_integers::<Binius>();
}

#[test]
fn a_column_is_held_to_its_bound() {
    suite::a_column_is_held_to_its_bound::<Binius>();
}

#[test]
fn a_proof_is_of_one_statement() {
    suite::a_proof_is_of_one_statement::<Binius>();
}

#[test]
fn a_changed_proof_is_refused() {
    suite::a_changed_proof_is_refused::<Binius>(200);
}

/// The bytes of a circuit's constraints, and whether its words keep them.
fn finished(circuit: Circuit) -> (Vec<u8>, bool) {
    let (cs, words) = circuit.finish();
    let mut bytes = Vec::new();
    cs.serialize(&mut bytes).unwrap();
    let kept = words.map(|words| kept(&cs, &words));
    (bytes, kept.unwrap_or(true))
}

fn kept(cs: &ConstraintSystem, words: &[Word]) -> bool {
    cs.verify(&ValueVec::new_from_data(cs.n_const(), &cs.constants, words)).is_ok()
}

/// Sums carry as numbers do, at the ends of their range too.
#[test]
fn a_sum_is_one_modulo_two_to_the_64() {
    let mut rng = rand::rng();
    let ends = [0, 1, 2, u64::MAX, u64::MAX - 1, 1 << 63, (1 << 63) - 1];
    for _ in 0..500 {
        let [a, b] = [(); 2].map(|()| match rng.random_range(0..3) {
            0 => ends[rng.random_range(0..ends.len())],
            _ => rng.random(),
        });
        let mut circuit = Circuit::new(true);
        let [one, other] = [a, b].map(|number| circuit.commit(u64::MAX, |_| number));
        let sum = circuit.sum(&one, &other);
        assert_eq!(circuit.read(&sum), a.wrapping_add(b), "{a} + {b}");
        assert!(finished(circuit).1, "{a} + {b}");
    }
}

/// Every order of a few records comes out of a network as it was asked for, and the network is
/// the same whatever its order: the one a verifier writes.
#[test]
fn a_network_puts_records_in_every_order() {
    fn orders(count: usize) -> Vec<Vec<usize>> {
        if count == 0 {
            return vec![vec![]];
        }
        let shorter = orders(count - 1);
        let into = |order: &Vec<usize>| {
            let at = |at| [&order[..at], &[count - 1], &order[at..]].concat();
            (0..count).map(at).collect::<Vec<Vec<usize>>>()
        };
        shorter.iter().flat_map(into).collect()
    }
    let network = |count: usize, order: Option<&[usize]>| {
        let mut circuit = Circuit::new(order.is_some());
        let records = (0..count)
            .map(|k| {
                vec![circuit.commit(u64::MAX, |_| k as u64), plain(ValueIndex::constant(0), 1)]
            })
            .collect();
        let identity: Vec<usize> = (0..count).collect();
        let out = permuted(&mut circuit, records, order.unwrap_or(&identity));
        let read: Vec<usize> = match order {
            Some(_) => out.iter().map(|record| circuit.read(&record[0]) as usize).collect(),
            None => vec![],
        };
        (finished(circuit), read)
    };
    for count in 1..=7 {
        let ((verifier, _), _) = network(count, None);
        for order in orders(count) {
            let ((bytes, kept), read) = network(count, Some(&order));
            assert!(kept, "{order:?}");
            assert_eq!(read, order);
            assert_eq!(bytes, verifier, "{order:?}");
        }
    }
}

/// A trace of public columns alone commits no words of its own.
#[test]
fn a_statement_without_a_private_column_proves() {
    let spec = support::one_constraint(0, &[zkfol_field::Op::Const(0)]);
    let mut spec = spec;
    // One public column of two cells, both zero.
    spec[9..13].copy_from_slice(&1u32.to_be_bytes());
    spec[13..17].copy_from_slice(&1u32.to_be_bytes());
    spec.extend([0; 16]);
    let options = suite::options::<Binius>().next().unwrap();
    let (statement, proof) = prove(&spec, &[], &options).unwrap();
    assert_eq!(verify(&statement, &proof), Ok(()));
}

/// The count of queries, and of the level a circuit can reach at all.
#[test]
fn the_security_is_counted() {
    let machine = support::fixture("regs_mod_1000");
    let options = suite::options::<Binius>().next().unwrap();
    let (statement, _) = prove(&machine.spec, machine.witness(), &options).unwrap();
    let read = Statement::read(&statement).unwrap();
    let (cs, _) = rules::circuit(&read, None).unwrap().finish();
    assert_eq!(security::queries(&cs, 100), Ok(148));
    let said = security::queries(&cs, u8::MAX);
    assert!(
        matches!(said, Err(Refusal::SecurityOutOfReach { reached: 110..=120, .. })),
        "{said:?}"
    );
}
