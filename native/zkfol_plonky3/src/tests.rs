//! Honest proofs verify, and nothing else does.
//!
//! Run with `cargo test --release`: in a debug build Plonky3's own prover checks every
//! constraint and panics at a forged trace, and here the verdict has to be the verifier's.

use std::collections::HashMap;

use rand::RngExt;
use zkfol_field::Bound;

use super::*;
use crate::layout::{Layout, Table};

#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;
use support::{fixture, fixtures, forged, regs_mod, Fixture};

const FIELDS: [Field; 2] = [Field::Goldilocks, Field::KoalaBear];

fn options() -> impl Iterator<Item = Options> {
    FIELDS.into_iter().flat_map(|field| {
        [false, true].map(|private| Options { field, private, ..Options::default() })
    })
}

/// The statement an honest prover writes for `fixture`, or none where a cell does not fit the
/// field. Where a private one would refuse the witness, its bounds follow the witness here.
fn stated(fixture: &Fixture, options: &Options) -> Option<Vec<u8>> {
    let spec = Spec::read(&fixture.spec).unwrap();
    let plan = |private| bounds::plan(&spec, fixture.witness(), &Options { private, ..*options });
    let bounds = plan(options.private).or_else(|_| plan(false)).ok()?;
    Some(Statement::write(Prover::Plonky3, options, &bounds, &fixture.spec))
}

/// A proof of `cells` against `statement` with none of the prover's own checks, `tamper`
/// having had the committed columns last.
fn proof_of(
    statement: &Statement,
    cells: &[Vec<i64>],
    tamper: impl Fn(&Layout, &mut Vec<Vec<i64>>),
) -> Vec<u8> {
    with_suite!(statement.options, S => {
        let stark = Stark::<S>::new(statement, rand::make_rng()).unwrap();
        let mut columns = trace::columns(&stark.layout, cells);
        tamper(&stark.layout, &mut columns);
        stark.prove(&columns).unwrap()
    })
}

/// The verdict on a proof of `cells` against `statement`.
fn verdict(
    statement: &[u8],
    cells: &[Vec<i64>],
    tamper: impl Fn(&Layout, &mut Vec<Vec<i64>>),
) -> Result<(), Refusal> {
    let proof = proof_of(&Statement::read(statement).unwrap(), cells, tamper);
    verify(statement, &proof)
}

fn rejected(verdict: &Result<(), Refusal>) -> bool {
    matches!(verdict, Err(Refusal::Rejected { step: "the constraints" | "the lookups" }))
}

#[test]
fn honest_statements_prove_and_verify() {
    for fixture in fixtures() {
        for options in options() {
            let name = format!("{} {options:?}", fixture.name);
            match prove(&fixture.spec, fixture.witness(), &options) {
                Ok((statement, proof)) => {
                    assert_eq!(verify(&statement, &proof), Ok(()), "{name}");
                    assert_eq!(Some(statement), stated(&fixture, &options), "{name}");
                }
                // A cell of 62, 41 or 33 bits is no element of a 31-bit field, and 33 are one
                // more than a private proof gives each side of a product on Goldilocks.
                Err(refusal) => {
                    let long = match fixture.name {
                        "fib_regs_89" | "paid_2p40" => options.field == Field::KoalaBear,
                        "power_2p32" => options.field == Field::KoalaBear || options.private,
                        _ => false,
                    };
                    assert!(long, "{name}: {refusal}");
                    assert!(
                        matches!(refusal, Refusal::CellOutOfRange { .. }),
                        "{name}: {refusal}"
                    );
                }
            }
        }
    }
}

/// Privacy opens more and doubles the trace, so here the terms that shrink with it run lowest.
#[test]
fn a_long_private_trace_reaches_the_level_on_either_field() {
    let machine = regs_mod("regs_mod_8000", 8000);
    for field in FIELDS {
        let options = Options { field, private: true, ..Options::default() };
        let (statement, proof) = prove(&machine.spec, machine.witness(), &options).unwrap();
        assert_eq!(verify(&statement, &proof), Ok(()), "{field:?}");
    }
}

#[test]
fn a_false_witness_is_refused_before_it_is_proved() {
    for forged in forged().iter().filter(|forged| !forged.cells.is_empty()) {
        let honest = fixture(forged.statement);
        let own = Fixture { cells: forged.applied(&honest), ..honest };
        let refusal = prove(&own.spec, own.witness(), &Options::default()).unwrap_err();
        assert!(matches!(refusal, Refusal::Violated { .. }), "{}: {refusal}", forged.forgery);
    }
}

/// The mutation suite, each forgery against the honest statement and, where its cells can be
/// bounded at all, against the statement its own forger would write.
#[test]
fn the_verifier_refuses_every_forged_trace() {
    let mut refused = 0;
    for forged in forged() {
        for options in options().filter(|options| forged.is_for(options.field)) {
            let honest = fixture(forged.statement);
            let Some(statement) = stated(&honest, &options) else {
                continue;
            };
            let name = format!("{} of {} {options:?}", forged.forgery, honest.name);

            let cells = forged.applied(&honest);
            let shifts = Spec::read(&honest.spec).unwrap().shifts;
            // A shift by one row is the next row of its own column: no value to claim.
            if forged.shifts.iter().any(|&(shift, ..)| shifts[shift].amount == 1) {
                continue;
            }
            let claim = |layout: &Layout, columns: &mut Vec<Vec<i64>>| {
                for &(shift, row, value) in &forged.shifts {
                    let crate::layout::Down::Copy(column) = layout.downs[shift] else {
                        unreachable!()
                    };
                    columns[column][row] = value;
                }
            };
            let said = verdict(&statement, &cells, claim);
            assert!(rejected(&said), "{name}: {said:?}");
            refused += 1;

            let own = Fixture { cells, ..honest };
            if let Some(statement) = stated(&own, &options) {
                let said = verdict(&statement, &own.cells, claim);
                assert!(rejected(&said), "{name}, on its own bounds: {said:?}");
            }
        }
    }
    assert_eq!(refused, 94);
}

/// Change one cell of each column on the last row, which no root holds on, and one anywhere:
/// the verifier and the reference checker give one verdict on both, the bounds aside.
#[test]
fn the_verifier_agrees_with_the_integers() {
    let mut rng = rand::rng();
    for fixture in fixtures() {
        let statement = stated(&fixture, &Options::default()).unwrap();
        let read = Statement::read(&statement).unwrap();
        let (rows, mut kept) = (read.spec.rows(), 0);
        for column in read.spec.public.len()..read.spec.num_cols {
            let row = rng.random_range(0..rows);
            let value = [0, 1, 2, 255, 256, fixture.cells[column][row] + 256][row % 6];
            for (row, value) in [(rows - 1, fixture.cells[column][rows - 1] + 1), (row, value)] {
                let mut cells = fixture.cells.clone();
                cells[column][row] = value;

                let Bound::Bits(bits) = read.bounds[column] else { unreachable!() };
                let holds =
                    i128::from(value) >> bits == 0 && witness::check(&read.spec, &cells).is_ok();
                let said = verdict(&statement, &cells, |_, _| {});
                let name = format!("{} column {column} row {row} at {value}", fixture.name);
                assert_eq!(said.is_ok(), holds, "{name}: {said:?}");
                kept += usize::from(holds);
            }
        }
        assert!(kept > 0, "{}: no edit left it true", fixture.name);
    }
}

type Tamper = fn(&Layout, &mut Vec<Vec<i64>>);

/// Each column the layout adds is held to what it is for, and so is the padding.
#[test]
fn the_verifier_refuses_every_forged_auxiliary_column() {
    fn move_one(counts: &mut [i64]) {
        let from = counts.iter().position(|&count| count > 0).unwrap();
        counts[from] -= 1;
        counts[from + 1] += 1;
    }
    let cases: [(&str, &str, Tamper); 8] = [
        ("a copy past the end", "power_2p32", |layout, columns| {
            columns[layout.copies[0].column][64 - 32] = 1;
        }),
        ("a copy on the padding", "power_2p32", |layout, columns| {
            columns[layout.copies[0].column][200] = 1;
        }),
        ("a range count", "regs_mod_1000", |layout, columns| {
            move_one(&mut columns[layout.tables[0].counts]);
        }),
        ("a limb", "regs_mod_1000", |layout, columns| {
            let mut queries = layout.tables.iter().flat_map(|table| &table.queries);
            let wide = queries.find(|query| !query.limbs.is_empty()).unwrap();
            columns[wide.limbs[0].0][0] += 1;
        }),
        // The limbs still add up to 2^40, and only the range of one of them refuses it.
        ("a limb past its table", "paid_2p40", |layout, columns| {
            let mut queries = layout.tables.iter().flat_map(|table| &table.queries);
            let wide = queries.find(|query| query.limbs.len() > 4).unwrap();
            columns[wide.limbs[3].0][0] += 256;
            columns[wide.limbs[4].0][0] -= 1;
        }),
        ("a read count", "hopped_64", |layout, columns| {
            move_one(&mut columns[layout.memories[0].counts]);
        }),
        ("a public cell", "fib_doubled_mod_10000", |_, columns| columns[0][15] += 1),
        ("a public cell on the padding", "fib_doubled_mod_10000", |_, columns| {
            columns[0][100] += 1;
        }),
    ];
    for (name, statement, tamper) in cases {
        for options in options() {
            let fixture = fixture(statement);
            let Some(statement) = stated(&fixture, &options) else {
                continue;
            };
            let said = verdict(&statement, &fixture.cells, tamper);
            assert!(rejected(&said), "{name} {options:?}: {said:?}");
        }
    }
}

/// The tables of a column's limbs hold it to its bound, and to not a bit more.
#[test]
fn limbs_hold_a_column_to_its_bound() {
    let statements = fixtures().into_iter().flat_map(|fixture| {
        options().filter_map(|options| stated(&fixture, &options)).collect::<Vec<_>>()
    });
    for statement in statements {
        let statement = Statement::read(&statement).unwrap();
        let layout = Layout::new(&statement, 1);
        let asked = |table: &Table| {
            table.queries.iter().map(|query| (query.column, table.bits)).collect::<Vec<_>>()
        };
        let ones = layout.booleans.iter().map(|&column| (column, 1));
        let widths: HashMap<usize, u32> =
            ones.chain(layout.tables.iter().flat_map(asked)).collect();
        for query in layout.tables.iter().flat_map(|table| &table.queries) {
            if let Some(&Bound::Bits(bits)) = statement.bounds.get(query.column) {
                let upper: u32 = query.limbs.iter().map(|(limb, _)| widths[limb]).sum();
                assert_eq!(widths[&query.column] + upper, bits, "column {}", query.column);
            }
        }
    }
}

/// A payment one short of its price leaves a slack of `-1`, which is `p - 1` to the field and
/// keeps every constraint. The forger spells that number in the limbs and counts it as asked for,
/// so what refuses it is the table of the top limb, which is narrower than the others.
#[test]
fn a_slack_below_zero_is_not_spelled_as_the_field_has_it() {
    let paid = fixture("paid_2p40");
    let options = Options { private: true, ..Options::default() };
    let p = options.field.modulus();
    let (price, slack) = (1, 3);
    let mut cells = paid.cells.clone();
    cells[price] = cells[0].iter().map(|side| side + 1).collect();
    cells[slack].fill(-1);
    let said = verdict(&stated(&paid, &options).unwrap(), &cells, |layout, columns| {
        for query in layout.tables.iter().flat_map(|table| &table.queries) {
            for (k, &(limb, shift)) in query.limbs.iter().enumerate() {
                if query.column == slack {
                    let end = query.limbs.get(k + 1).map_or(64, |next| next.1);
                    let mask = (1 << (end - shift)) - 1;
                    columns[limb].fill((((p - 1) >> shift) & mask) as i64);
                }
            }
        }
        for table in &layout.tables {
            let mut counts = vec![0; layout.height];
            for query in &table.queries {
                for row in 0..layout.height {
                    let cell = |column: usize, shift| i128::from(columns[column][row]) << shift;
                    let upper: i128 = query.limbs.iter().map(|&(l, shift)| cell(l, shift)).sum();
                    let entry = (cell(query.column, 0) - upper).rem_euclid(p.into());
                    if entry < 1 << table.bits {
                        counts[entry as usize] += 1;
                    }
                }
            }
            columns[table.counts] = counts;
        }
    });
    assert!(rejected(&said), "{said:?}");
}

/// The statement fixes the height. A trace written out twice is refused for that alone.
#[test]
fn a_proof_at_another_height_is_refused() {
    for fixture in fixtures() {
        let statement = stated(&fixture, &Options::default()).unwrap();
        let twice = |_: &Layout, columns: &mut Vec<Vec<i64>>| {
            columns.iter_mut().for_each(|column| column.extend_from_within(..));
        };
        assert_eq!(verdict(&statement, &fixture.cells, twice), Err(Refusal::OtherHeight));
    }
}

/// A proof belongs to every byte of its statement.
#[test]
fn a_proof_is_of_one_statement() {
    for options in options() {
        let machine = fixture("regs_mod_1000");
        let (statement, proof) = prove(&machine.spec, machine.witness(), &options).unwrap();
        assert_eq!(verify(&statement, &proof), Ok(()));

        // The wrapper up to the spec, all of it: thirteen bytes and one for every bound.
        let spec = 13 + machine.cells.len();
        for at in (0..spec + 30).chain((spec + 30..statement.len()).step_by(17)) {
            let mut other = statement.clone();
            other[at] ^= 1 << (at % 8);
            assert!(verify(&other, &proof).is_err(), "{options:?}: byte {at}");
        }
        for other in self::options().filter(|other| *other != options) {
            let other = stated(&machine, &other).unwrap();
            assert!(verify(&other, &proof).is_err());
        }
        let stricter = Options { security: options.security + 1, ..options };
        assert!(verify(&stated(&machine, &stricter).unwrap(), &proof).is_err());
        let shorter = regs_mod("regs_mod_999", 999);
        assert!(verify(&stated(&shorter, &options).unwrap(), &proof).is_err());
    }
}

#[test]
fn a_changed_proof_is_refused() {
    let mut rng = rand::rng();
    for options in options() {
        let bounds = fixture("bounds_42");
        let (statement, proof) = prove(&bounds.spec, bounds.witness(), &options).unwrap();
        assert_eq!(verify(&statement, &proof), Ok(()));

        let ends = (0..50).chain(proof.len() - 50..proof.len());
        let places: Vec<usize> =
            ends.chain((0..100).map(|_| rng.random_range(0..proof.len()))).collect();
        for at in places {
            let mut changed = proof.clone();
            changed[at] ^= 1 << rng.random_range(0..8);
            let said = verify(&statement, &changed).unwrap_err();
            assert!(!matches!(said, Refusal::Stopped { .. }), "byte {at}: {said}");
            assert!(verify(&statement, &proof[..at]).is_err(), "cut at {at}");
        }
        let longer = [proof.as_slice(), &[0]].concat();
        assert_eq!(verify(&statement, &longer), Err(Refusal::NotAProof));
    }
}

/// The bounds are the verifier's to judge. Here a KoalaBear quotient may be any element of the
/// field, and nothing else about the proofs is wrong: with the bounds taken on trust the true
/// trace verifies, and so does the false one, whose quotient makes up for another remainder
/// modulo the prime.
#[test]
fn bounds_that_let_a_constraint_wrap_are_refused_with_a_valid_proof() {
    let honest = fixture("regs_mod_1000");
    let is_for = |forged: &support::Forged| {
        forged.forgery == "wrong_quotient" && forged.field == Some(Field::KoalaBear)
    };
    let forged = forged().into_iter().find(is_for).unwrap();
    let options = Options { field: Field::KoalaBear, ..Options::default() };
    let mut loose = Statement::read(&stated(&honest, &options).unwrap()).unwrap();
    loose.bounds[3] = Bound::Bits(31);
    let bytes = Statement::write(loose.prover, &options, &loose.bounds, &honest.spec);

    for cells in [&honest.cells, &forged.applied(&honest)] {
        let proof = proof_of(&loose, cells, |_, _| {});
        let trusting = Stark::<koala_bear::Plain>::new(&loose, rand::make_rng()).unwrap();
        assert_eq!(trusting.verify(&proof), Ok(()));
        assert_eq!(verify(&bytes, &proof), Err(Refusal::ConstraintWraps { root: 9 }));
    }
}

#[test]
fn security_out_of_reach_is_refused() {
    let machine = fixture("regs_mod_1000");
    let asked = |security, field| {
        let options = Options { security, field, private: false };
        prove(&machine.spec, machine.witness(), &options).map(|_| ())
    };
    assert_eq!(asked(105, Field::Goldilocks), Ok(()));
    for field in FIELDS {
        let refusal = asked(128, field).unwrap_err();
        assert!(matches!(refusal, Refusal::SecurityOutOfReach { bits: 128, .. }), "{refusal}");
    }
    let refusal = asked(99, Field::Goldilocks).unwrap_err();
    assert_eq!(refusal, Refusal::SecurityTooLow { bits: 99, least: 100 });
}
