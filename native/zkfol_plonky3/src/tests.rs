//! Honest proofs verify, and nothing else does.
//!
//! Run with `cargo test --release`: in a debug build Plonky3's own prover checks every
//! constraint and panics at a forged trace, and here the verdict has to be the verifier's.

use std::collections::HashMap;

use zkfol_field::layout::{Down, Layout, Table};
use zkfol_field::Bound;

use super::*;

#[path = "../../zkfol_field/tests/support/suite.rs"]
mod suite;
#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;
use suite::{options, stated, Tested};
use support::{fixture, forged, regs_mod};

const FIELDS: [Field; 2] = [Field::Goldilocks, Field::KoalaBear];

struct Plonky3;

impl Tested for Plonky3 {
    const PROVER: Prover = Prover::Plonky3;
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

/// A proof of `cells` against `statement` with none of the prover's own checks, `tamper`
/// having had the committed columns last.
fn proof_of(
    statement: &Statement,
    cells: &[Vec<i64>],
    tamper: impl Fn(&Layout, &mut Vec<Vec<i64>>),
) -> Vec<u8> {
    with_suite!(statement.options, S => {
        let stark = Stark::<S>::new(statement, rand::make_rng()).unwrap();
        let mut columns = columns(&stark.layout, cells);
        tamper(&stark.layout, &mut columns);
        stark.prove(&columns).unwrap()
    })
}

/// The verdict on a proof of `cells` against `statement`, `tamper` having had the columns last.
fn tampered(
    statement: &[u8],
    cells: &[Vec<i64>],
    tamper: impl Fn(&Layout, &mut Vec<Vec<i64>>),
) -> Result<(), Refusal> {
    let proof = proof_of(&Statement::read(statement).unwrap(), cells, tamper);
    verify(statement, &proof)
}

#[test]
fn honest_statements_prove_and_verify() {
    suite::honest_statements_prove_and_verify::<Plonky3>();
}

#[test]
fn a_false_witness_is_refused_before_it_is_proved() {
    suite::a_false_witness_is_refused_before_it_is_proved::<Plonky3>();
}

#[test]
fn the_verifier_refuses_every_forged_trace() {
    assert_eq!(suite::the_verifier_refuses_every_forged_trace::<Plonky3>(), 94);
}

#[test]
fn the_verifier_agrees_with_the_integers() {
    suite::the_verifier_agrees_with_the_integers::<Plonky3>();
}

#[test]
fn a_column_is_held_to_its_bound() {
    suite::a_column_is_held_to_its_bound::<Plonky3>();
}

#[test]
fn a_proof_is_of_one_statement() {
    suite::a_proof_is_of_one_statement::<Plonky3>();
}

#[test]
fn a_changed_proof_is_refused() {
    suite::a_changed_proof_is_refused::<Plonky3>(200);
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
        for options in options::<Plonky3>() {
            let fixture = fixture(statement);
            let Some(statement) = stated::<Plonky3>(&fixture, &options) else {
                continue;
            };
            let said = tampered(&statement, &fixture.cells, tamper);
            assert!(
                matches!(said, Err(Refusal::Rejected { .. })),
                "{name} {options:?}: {said:?}"
            );
        }
    }
}

/// The tables of a column's limbs hold it to its bound, and to not a bit more.
#[test]
fn limbs_hold_a_column_to_its_bound() {
    let statements = support::fixtures().into_iter().flat_map(|fixture| {
        options::<Plonky3>()
            .filter_map(|options| stated::<Plonky3>(&fixture, &options))
            .collect::<Vec<_>>()
    });
    for statement in statements {
        let statement = Statement::read(&statement).unwrap();
        let layout = Layout::new(&statement, 1).unwrap();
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
    let p = options.field.modulus().as_i128();
    let (price, slack) = (1, 3);
    let mut cells = paid.cells.clone();
    cells[price] = cells[0].iter().map(|side| side + 1).collect();
    cells[slack].fill(-1);
    let said =
        tampered(&stated::<Plonky3>(&paid, &options).unwrap(), &cells, |layout, columns| {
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
                        let cell =
                            |column: usize, shift| i128::from(columns[column][row]) << shift;
                        let upper: i128 =
                            query.limbs.iter().map(|&(l, shift)| cell(l, shift)).sum();
                        let entry = (cell(query.column, 0) - upper).rem_euclid(p);
                        if entry < 1 << table.bits {
                            counts[entry as usize] += 1;
                        }
                    }
                }
                columns[table.counts] = counts;
            }
        });
    assert!(matches!(said, Err(Refusal::Rejected { .. })), "{said:?}");
}

/// The statement fixes the height. A trace written out twice is refused for that alone.
#[test]
fn a_proof_at_another_height_is_refused() {
    for fixture in support::fixtures() {
        let statement = stated::<Plonky3>(&fixture, &Options::default()).unwrap();
        let twice = |_: &Layout, columns: &mut Vec<Vec<i64>>| {
            columns.iter_mut().for_each(|column| column.extend_from_within(..));
        };
        assert_eq!(tampered(&statement, &fixture.cells, twice), Err(Refusal::OtherHeight));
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
    let mut loose = Statement::read(&stated::<Plonky3>(&honest, &options).unwrap()).unwrap();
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
