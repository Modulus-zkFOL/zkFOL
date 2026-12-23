//! What every prover crate is held to: honest proofs verify, and nothing else does.
//!
//! A crate says how it proves, and how it would with none of its own checks. Then the verdict
//! on a forged trace is the verifier's, and not the prover's refusal to make a proof of it.

// Each crate that includes this module uses its own part of it.
#![allow(dead_code)]

use rand::RngExt;
use zkfol_field::{
    bounds, witness, Bound, Field, Op, Options, Proved, Prover, Refusal, Spec, Statement,
};

use super::support::{fixture, fixtures, forged, one_constraint, regs_mod, Fixture};

/// A prover crate, as these tests see it.
pub trait Tested {
    const PROVER: Prover;
    /// Whether it commits a copy of a shift, which a forger could claim values of.
    const COPIES: bool;

    fn prove(spec: &[u8], witness: &[Vec<i64>], options: &Options) -> Proved;

    fn verify(statement: &[u8], proof: &[u8]) -> Result<(), Refusal>;

    /// The verdict on `cells` against `statement`, where the prover asks nothing of them. Each
    /// of `claims` is a shift, a row and a value it is claimed to read there.
    fn verdict(
        statement: &[u8],
        cells: &[Vec<i64>],
        claims: &[(usize, usize, i64)],
    ) -> Result<(), Refusal>;

    /// Whether `cells` keep the rules that the verifier holds them to.
    fn holds(statement: &[u8], cells: &[Vec<i64>]) -> bool {
        Self::verdict(statement, cells, &[]).is_ok()
    }
}

/// Every setting the crate proves at.
pub fn options<C: Tested>() -> impl Iterator<Item = Options> {
    let private = if C::PROVER.hides() { vec![false, true] } else { vec![false] };
    C::PROVER.fields().iter().flat_map(move |&field| {
        let options = move |private| Options { field, private, ..Options::default() };
        private.clone().into_iter().map(options)
    })
}

/// The statement an honest prover writes for `fixture`, or none where a cell does not fit the
/// field. Where a private one would refuse the witness, its bounds follow the witness here.
pub fn stated<C: Tested>(fixture: &Fixture, options: &Options) -> Option<Vec<u8>> {
    let spec = Spec::read(&fixture.spec).unwrap();
    let plan = |private| bounds::plan(&spec, fixture.witness(), &Options { private, ..*options });
    let bounds = plan(options.private).or_else(|_| plan(false)).ok()?;
    Some(Statement::write(C::PROVER, options, &bounds, &fixture.spec))
}

fn rejected(verdict: &Result<(), Refusal>) -> bool {
    matches!(verdict, Err(Refusal::Rejected { step: "the constraints" | "the lookups" }))
}

pub fn honest_statements_prove_and_verify<C: Tested>() {
    for fixture in fixtures() {
        for options in options::<C>() {
            let name = format!("{} {options:?}", fixture.name);
            match C::prove(&fixture.spec, fixture.witness(), &options) {
                Ok((statement, proof)) => {
                    assert_eq!(C::verify(&statement, &proof), Ok(()), "{name}");
                    assert_eq!(Some(statement), stated::<C>(&fixture, &options), "{name}");
                }
                // A cell of 62, 41 or 33 bits is no element of a 31-bit field, and 33 are one
                // more than a private proof gives each side of a product on Goldilocks.
                Err(refusal) => {
                    let small = options.field.bits() == 31;
                    let long = match fixture.name {
                        "fib_regs_89" | "paid_2p40" => small,
                        "power_2p32" => {
                            small || options.private && options.field == Field::Goldilocks
                        }
                        _ => false,
                    };
                    assert!(long, "{name}: {refusal}");
                    let refused = matches!(refusal, Refusal::CellOutOfRange { .. });
                    assert!(refused, "{name}: {refusal}");
                }
            }
        }
    }
}

pub fn a_false_witness_is_refused_before_it_is_proved<C: Tested>() {
    let options = options::<C>().next().unwrap();
    for forged in forged().iter().filter(|forged| !forged.cells.is_empty()) {
        let honest = fixture(forged.statement);
        let own = Fixture { cells: forged.applied(&honest), ..honest };
        let refusal = C::prove(&own.spec, own.witness(), &options).unwrap_err();
        assert!(matches!(refusal, Refusal::Violated { .. }), "{}: {refusal}", forged.forgery);
    }
}

/// The mutation suite, each forgery against the honest statement and, where its cells can be
/// bounded at all, against the statement its own forger would write. This is how many of the
/// first there are.
pub fn the_verifier_refuses_every_forged_trace<C: Tested>() -> usize {
    let mut refused = 0;
    for forged in forged() {
        for options in options::<C>().filter(|options| forged.is_for(options.field)) {
            let honest = fixture(forged.statement);
            let Some(statement) = stated::<C>(&honest, &options) else {
                continue;
            };
            // A shift by one row is the next row of its own column: no value to claim.
            let shifts = Spec::read(&honest.spec).unwrap().shifts;
            let copied = |shift: usize| C::COPIES && shifts[shift].amount > 1;
            if !forged.shifts.iter().all(|&(shift, ..)| copied(shift)) {
                continue;
            }
            let name = format!("{} of {} {options:?}", forged.forgery, honest.name);
            let own = Fixture { cells: forged.applied(&honest), ..honest };
            let said = C::verdict(&statement, &own.cells, &forged.shifts);
            assert!(rejected(&said), "{name}: {said:?}");
            refused += 1;
            if let Some(statement) = stated::<C>(&own, &options) {
                let said = C::verdict(&statement, &own.cells, &forged.shifts);
                assert!(rejected(&said), "{name}, on its own bounds: {said:?}");
            }
        }
    }
    refused
}

/// The number below the modulus that `cell` is in `field`, where an `i64` can hold it. Where
/// none can, no limbs of the bits it has would add up to it.
fn reduced(field: Field, cell: i64) -> i64 {
    i64::try_from(field.modulus()).map_or(cell, |modulus| cell.rem_euclid(modulus))
}

/// A column holds the numbers that its bound spells and no other: not one more, and none below
/// zero, which a field has as one near its modulus.
pub fn a_column_is_held_to_its_bound<C: Tested>() {
    for &field in C::PROVER.fields() {
        let options = Options { field, ..Options::default() };
        for bits in 1..field.bits().min(i64::BITS) {
            let spec = one_constraint(1, &[Op::Const(0)]);
            let statement = Statement::write(C::PROVER, &options, &[Bound::Bits(bits)], &spec);
            let most = i64::MAX >> (63 - bits);
            for cell in [0, 1, most, most.wrapping_add(1), -1, -8, -most] {
                let cell = reduced(field, cell);
                let holds = (0..=most).contains(&cell);
                let name = format!("{field:?}: {cell} of {bits} bits");
                assert_eq!(C::holds(&statement, &[vec![0, cell]]), holds, "{name}");
            }
        }
    }
}

/// Change one cell of each column on the last row, which no root holds on, and one anywhere:
/// the verifier and the reference checker give one verdict on both, the bounds aside.
pub fn the_verifier_agrees_with_the_integers<C: Tested>() {
    let mut rng = rand::rng();
    let options = options::<C>().next().unwrap();
    for fixture in fixtures() {
        let Some(statement) = stated::<C>(&fixture, &options) else {
            continue;
        };
        let read = Statement::read(&statement).unwrap();
        let (rows, mut kept) = (read.spec.rows(), 0);
        for column in read.spec.public.len()..read.spec.num_cols {
            let row = rng.random_range(0..rows);
            let value = [0, 1, 2, 255, 256, fixture.cells[column][row] + 256][row % 6];
            for (row, value) in [(rows - 1, fixture.cells[column][rows - 1] + 1), (row, value)] {
                let value = reduced(options.field, value);
                let mut cells = fixture.cells.clone();
                cells[column][row] = value;
                let Bound::Bits(bits) = read.bounds[column] else { unreachable!() };
                let bounded = bits > 63 || value >> bits == 0;
                let holds = bounded && witness::check(&read.spec, &cells).is_ok();
                let name = format!("{} column {column} row {row} at {value}", fixture.name);
                assert_eq!(C::holds(&statement, &cells), holds, "{name}");
                kept += usize::from(holds);
            }
        }
        assert!(kept > 0, "{}: no edit left it true", fixture.name);
    }
}

/// A proof belongs to every byte of its statement.
pub fn a_proof_is_of_one_statement<C: Tested>() {
    for options in options::<C>() {
        let machine = fixture("regs_mod_1000");
        let (statement, proof) = C::prove(&machine.spec, machine.witness(), &options).unwrap();
        assert_eq!(C::verify(&statement, &proof), Ok(()));

        // The wrapper up to the spec, all of it: thirteen bytes and one for every bound.
        let spec = 13 + machine.cells.len();
        for at in (0..spec + 30).chain((spec + 30..statement.len()).step_by(17)) {
            let mut other = statement.clone();
            other[at] ^= 1 << (at % 8);
            assert!(C::verify(&other, &proof).is_err(), "{options:?}: byte {at}");
        }
        for other in self::options::<C>().filter(|other| *other != options) {
            let other = stated::<C>(&machine, &other).unwrap();
            assert!(C::verify(&other, &proof).is_err());
        }
        let stricter = Options { security: options.security + 1, ..options };
        assert!(C::verify(&stated::<C>(&machine, &stricter).unwrap(), &proof).is_err());
        let shorter = regs_mod("regs_mod_999", 999);
        assert!(C::verify(&stated::<C>(&shorter, &options).unwrap(), &proof).is_err());
    }
}

/// `places` bytes changed by a bit each, wherever they are, and the proof cut and lengthened.
pub fn a_changed_proof_is_refused<C: Tested>(places: usize) {
    let mut rng = rand::rng();
    for options in options::<C>() {
        let bounds = fixture("bounds_42");
        let (statement, proof) = C::prove(&bounds.spec, bounds.witness(), &options).unwrap();
        assert_eq!(C::verify(&statement, &proof), Ok(()));

        let ends = (0..places / 4).chain(proof.len() - places / 4..proof.len());
        let within = (0..places / 2).map(|_| rng.random_range(0..proof.len()));
        for at in ends.chain(within).collect::<Vec<usize>>() {
            let mut changed = proof.clone();
            changed[at] ^= 1 << rng.random_range(0..8);
            let said = C::verify(&statement, &changed).unwrap_err();
            assert!(!matches!(said, Refusal::Stopped { .. }), "byte {at}: {said}");
            assert!(C::verify(&statement, &proof[..at]).is_err(), "cut at {at}");
        }
        let longer = [proof.as_slice(), &[0]].concat();
        assert_eq!(C::verify(&statement, &longer), Err(Refusal::NotAProof));
    }
}
