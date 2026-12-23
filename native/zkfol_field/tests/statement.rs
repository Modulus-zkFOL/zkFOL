//! Statements, their bounds and their meaning, on real statements and on broken ones.

use zkfol_field::bounds::{check, plan};
use zkfol_field::{
    eval, witness, Bound, Field, Op, Options, Prover, Refusal, Rule, Spec, Statement,
};

mod support;
use support::{fixture, fixtures, forged, one_constraint};

const FIELDS: [Field; 2] = [Field::Goldilocks, Field::KoalaBear];

/// Everything a caller can choose that a plan depends on.
fn options() -> impl Iterator<Item = Options> {
    FIELDS.into_iter().flat_map(|field| {
        [false, true].map(|private| Options { field, private, ..Options::default() })
    })
}

/// A plain proof over `field`.
fn plain(field: Field) -> Options {
    Options { field, ..Options::default() }
}

/// `spec` wrapped for `field` with `bounds`.
fn wrapped(spec: &[u8], bounds: &[Bound], field: Field) -> Vec<u8> {
    Statement::write(Prover::Plonky3, &plain(field), bounds, spec)
}

#[test]
fn a_true_trace_keeps_every_rule_and_a_forged_one_breaks_the_rule_it_is_made_to() {
    for fixture in fixtures() {
        let spec = Spec::read(&fixture.spec).unwrap();
        assert_eq!(witness::check(&spec, &fixture.cells), Ok(()), "{}", fixture.name);
    }
    for forged in forged().iter().filter(|forged| !forged.cells.is_empty()) {
        let honest = fixture(forged.statement);
        let spec = Spec::read(&honest.spec).unwrap();
        let said = witness::check(&spec, &forged.applied(&honest)).unwrap_err();
        let Refusal::Violated { rule, .. } = said else { panic!("{}: {said}", forged.forgery) };
        let broken = match forged.forgery {
            "slack_below_zero" | "forged_remainder" => Rule::Word,
            "wrong_read" => Rule::Read,
            "wrong_multiset" => Rule::Selected,
            _ => Rule::Root,
        };
        assert_eq!(rule, broken, "{} of {}", forged.forgery, forged.statement);
    }
}

#[test]
fn a_witness_of_another_shape_is_refused() {
    let machine = fixture("bounds_42");
    let spec = Spec::read(&machine.spec).unwrap();
    let shape = Err(Refusal::WitnessShape { columns: 6, rows: 8 });
    assert_eq!(witness::check(&spec, &machine.cells[1..]), shape);
    let mut short = machine.cells.clone();
    short[3].pop();
    assert_eq!(witness::check(&spec, &short), shape);
}

/// The constraint system's reading and the reference checker's, on the values themselves: a
/// root vanishes exactly where one of its factors does.
#[test]
fn a_root_vanishes_where_a_factor_does() {
    #[derive(Clone, Copy)]
    struct Int(i128);
    impl std::ops::Add for Int {
        type Output = Int;
        fn add(self, other: Int) -> Int {
            Int(self.0 + other.0)
        }
    }
    impl std::ops::Mul for Int {
        type Output = Int;
        fn mul(self, other: Int) -> Int {
            Int(self.0 * other.0)
        }
    }
    let machine = fixture("hopped_64");
    let spec = Spec::read(&machine.spec).unwrap();
    // The last row is the one the rules leave free, so roots there are zero and not.
    for row in 0..spec.rows() {
        let value = |ops: &[Op]| {
            eval(ops, |op| match (op, spec.source(op)) {
                (Op::Const(k), _) => Int(k.into()),
                (_, Some(from)) => Int(machine.cells[from.column]
                    .get(row + from.amount)
                    .map_or(0, |&v| v.into())),
                _ => unreachable!(),
            })
        };
        let roots = value(spec.program.ops());
        assert_eq!(roots.len(), spec.program.num_roots());
        for (k, root) in roots.iter().enumerate() {
            let product: i128 = spec.program.factors(k).map(|ops| value(ops)[0].0).product();
            assert_eq!(root.0, product, "root {k} at row {row}");
        }
    }
}

#[test]
fn planned_bounds_hold_the_witness_and_are_accepted() {
    for fixture in fixtures() {
        let spec = Spec::read(&fixture.spec).unwrap();
        for options in options() {
            let bounds = match plan(&spec, fixture.witness(), &options) {
                Ok(bounds) => bounds,
                // The numbers of these run to 62, to 41 and to 33 bits.
                Err(refusal) => {
                    let wide = match fixture.name {
                        "fib_regs_89" | "paid_2p40" => options.field == Field::KoalaBear,
                        "power_2p32" => options.field == Field::KoalaBear || options.private,
                        _ => false,
                    };
                    assert!(wide, "{} {options:?}: {refusal}", fixture.name);
                    assert!(matches!(refusal, Refusal::CellOutOfRange { .. }), "{refusal}");
                    continue;
                }
            };
            for (cells, bound) in fixture.cells.iter().zip(&bounds) {
                if let Bound::Bits(bits) = bound {
                    assert!(cells.iter().all(|&v| i128::from(v) >> bits == 0));
                }
            }
            let read = Statement::read(&wrapped(&fixture.spec, &bounds, options.field)).unwrap();
            assert_eq!((read.bounds, read.spec), (bounds, spec.clone()));
        }
    }
}

/// What the module says the bounds tell a reader. A private proof's are those of a witness of
/// zeros, whatever its own witness is.
#[test]
fn private_bounds_say_nothing_of_the_witness() {
    let mut held = 0;
    for fixture in fixtures() {
        let spec = Spec::read(&fixture.spec).unwrap();
        let zeros = vec![vec![0; spec.rows()]; fixture.witness().len()];
        for options in options().filter(|options| options.private) {
            let bounds = plan(&spec, &zeros, &options).unwrap();
            if let Ok(own) = plan(&spec, fixture.witness(), &options) {
                assert_eq!(own, bounds, "{} {options:?}", fixture.name);
                held += 1;
            }
        }
    }
    assert_eq!(held, 14);
}

/// The plans of the register machine: its seven numbers, the index again, the ones and the
/// selectors. Only its clause's flag, the fifth, is in nothing that could wrap.
#[test]
fn a_column_is_checked_only_where_a_constraint_could_wrap() {
    let machine = fixture("regs_mod_1000");
    let spec = Spec::read(&machine.spec).unwrap();
    let bits = |options: Options| -> Vec<u32> {
        let bounds = plan(&spec, machine.witness(), &options).unwrap();
        bounds.iter().map(|bound| if let Bound::Bits(bits) = bound { *bits } else { 0 }).collect()
    };
    let expect = |options, numbers: [u32; 7], rank| {
        let expected = [numbers.to_vec(), vec![rank, 1, 1, 1, 1]].concat();
        assert_eq!(bits(options), expected, "{options:?}");
    };
    // As many limbs as the cells need, of ten bits each for a trace this long. The last has a
    // lookup of the 13 bits that 7918 has.
    expect(plain(Field::Goldilocks), [10, 20, 20, 10, 64, 10, 13], 10);
    expect(plain(Field::KoalaBear), [10, 20, 20, 10, 31, 10, 13], 10);
    // As many bits as the constraints leave, whatever the cells need.
    let private = |field| Options { private: true, ..plain(field) };
    expect(private(Field::Goldilocks), [63, 62, 62, 50, 64, 62, 13], 63);
    expect(private(Field::KoalaBear), [30, 30, 29, 17, 31, 30, 13], 30);
}

/// A private plan has only the constraint to go by, so it has to leave each column room for the
/// numbers people write: amounts in the smallest unit of a coin run to 57 bits.
#[test]
fn a_private_plan_shares_the_field_out() {
    let bits = |ops: &[Op]| {
        let spec = Spec::read(&one_constraint(3, ops)).unwrap();
        let options = Options { private: true, ..plain(Field::Goldilocks) };
        let bounds = plan(&spec, &vec![vec![0; 2]; 3], &options).unwrap();
        bounds.into_iter().map(|b| if let Bound::Bits(b) = b { b } else { 0 }).collect::<Vec<_>>()
    };
    let quotient = [Op::Up(0), Op::Const(1 << 32), Op::Mul, Op::Up(1), Op::Add];
    let amount = [Op::Up(2), Op::Add, Op::Const(-1_000_009_999_999), Op::Add];
    assert_eq!(bits(&[&quotient[..], &amount].concat()), [31, 62, 62]);
    let product = [Op::Up(0), Op::Up(1), Op::Mul, Op::Up(2), Op::Const(-1), Op::Mul, Op::Add];
    assert_eq!(bits(&product), [32, 32, 64]);
    let sum = [Op::Up(0), Op::Up(1), Op::Add, Op::Up(2), Op::Const(-1), Op::Mul, Op::Add];
    assert_eq!(bits(&sum), [63, 62, 64]);
}

/// A bound of every width on one column at a time: taken only while no constraint can wrap,
/// no lookup is lost and no cell outgrows the field.
#[test]
fn bounds_are_judged_and_not_trusted() {
    let machine = fixture("regs_mod_1000");
    let spec = Spec::read(&machine.spec).unwrap();
    let bounds = plan(&spec, machine.witness(), &plain(Field::KoalaBear)).unwrap();
    let with = |column: usize, bits| {
        let mut bounds = bounds.clone();
        bounds[column] = Bound::Bits(bits);
        check(&spec, &bounds, Field::KoalaBear)
    };
    // The quotient, which 7919 multiplies: at 19 bits the product passes the modulus.
    assert_eq!(with(3, 18), Ok(()));
    assert_eq!(with(3, 19), Err(Refusal::ConstraintWraps { root: 9 }));
    // The remainder beside it: 29 bits, and not the 31 of a cell that nothing checks.
    assert_eq!(with(1, 29), Ok(()));
    assert_eq!(with(1, 31), Err(Refusal::ConstraintWraps { root: 9 }));
    assert_eq!(with(1, 32), Err(Refusal::BoundTooWide { column: 1, bits: 32, limit: 31 }));

    // Three bits are an address in this trace, and what a pointer's lookup holds it to.
    let hops = fixture("hopped_64");
    let spec = Spec::read(&hops.spec).unwrap();
    let bounds = plan(&spec, hops.witness(), &plain(Field::Goldilocks)).unwrap();
    for (column, limit, what) in [(2, 3, "a pointer"), (9, 1, "an address bit")] {
        let mut bounds = bounds.clone();
        bounds[column] = Bound::Bits(limit + 1);
        let refusal = Err(Refusal::BoundTooWide { column, bits: limit + 1, limit });
        assert_eq!(check(&spec, &bounds, Field::Goldilocks), refusal, "{what}");
    }

    // The widest field has room for bounds longer than any cell, which no prover is given.
    let spec = Spec::read(&one_constraint(1, &[Op::Const(0)])).unwrap();
    for bits in 1..=256 {
        let taken = check(&spec, &[Bound::Bits(bits)], Field::Pallas).is_ok();
        assert_eq!(taken, bits < 64 || bits == 255, "{bits} bits");
    }
}

/// For a constraint that reads every column once the interval is exact, so the verdict has
/// to be: refused when some corner of the box reaches the modulus, and only then. A cell as
/// long as the modulus stops one short of it.
#[test]
fn a_constraint_is_refused_exactly_when_it_can_wrap() {
    for field in FIELDS {
        let p = field.modulus().as_i128();
        // k * x + y * z + c, with k the largest that keeps k * x under the modulus for an x
        // of 20 bits, and one more, and each of them negated.
        let edge = (p / ((1 << 20) - 1)) as i64;
        let (mut taken, mut refused) = (0, 0);
        for k in [1, edge, edge + 1, -edge, -edge - 1] {
            for c in [0, 1, -1, 1 << 29, -(1 << 29)] {
                let long = [field.bits(), 1, 1];
                for bits in [[1, 8, 8], [19, 10, 10], [20, 1, 1], [20, 10, 18], [21, 1, 1], long]
                {
                    let scaled = [Op::Const(k), Op::Up(0), Op::Mul];
                    let product = [Op::Up(1), Op::Up(2), Op::Mul, Op::Add];
                    let ops = [&scaled, &product[..], &[Op::Const(c), Op::Add]].concat();
                    let spec = Spec::read(&one_constraint(3, &ops)).unwrap();
                    let said = check(&spec, &bits.map(Bound::Bits), field);
                    let [x, y, z] = bits.map(|bits| p.min(1 << bits) - 1);
                    let corners = [0, x].into_iter().flat_map(|x| {
                        [0, y * z].map(|yz| i128::from(k) * x + yz + i128::from(c))
                    });
                    let wraps = corners.into_iter().any(|value| value.abs() >= p);
                    assert_eq!(
                        said.is_err(),
                        wraps,
                        "{k} * x + y * z + {c} at {bits:?}, {field:?}"
                    );
                    *if wraps { &mut refused } else { &mut taken } += 1;
                }
            }
        }
        assert!(taken > 30 && refused > 30, "{taken} taken, {refused} refused");
    }
}

/// A constant that is a multiple of the modulus vanishes in the field and not in the
/// integers, and so does a cell that can be one.
#[test]
fn a_factor_the_field_cannot_tell_from_zero_is_refused() {
    let p = Field::KoalaBear.modulus().as_i64();
    for (k, taken) in [(1, true), (p - 1, true), (p, false), (-p, false), (2 * p, false)] {
        let spec = one_constraint(1, &[Op::Up(0), Op::Const(k), Op::Mul]);
        let said = Statement::read(&wrapped(&spec, &[Bound::Bits(1)], Field::KoalaBear));
        assert_eq!(said.is_ok(), taken, "{k}");
    }
}

/// An address bit that is in a Word lookup as well is a bit all the same.
#[test]
fn the_tightest_of_a_columns_limits_is_its_bound() {
    let list = |list: &[u32]| list.iter().flat_map(|n| n.to_be_bytes()).collect::<Vec<u8>>();
    // Two rows of a value, an address bit in a lookup of eight, and what is read there.
    let bytes = one_constraint(3, &[Op::Const(0)]);
    let sections = list(&[1, 1, 8, 0, 0, 0, 1, 0, 1, 1, 2]);
    let spec = Spec::read(&[&bytes[..bytes.len() - 20], &sections].concat()).unwrap();
    let witness = [vec![5, 9], vec![0, 1], vec![5, 9]];
    assert_eq!(witness::check(&spec, &witness), Ok(()));
    for options in options() {
        let bounds = plan(&spec, &witness, &options).unwrap();
        assert_eq!(bounds[1], Bound::Bits(1));
        assert_eq!(check(&spec, &bounds, options.field), Ok(()));
    }
}

/// A true statement whose numbers no field holds is refused for that, and not as false.
#[test]
fn a_product_past_every_field_is_not_a_broken_rule() {
    let cube = [Op::Up(0), Op::Up(1), Op::Mul, Op::Up(2), Op::Mul];
    let product = [&cube[..], &cube, &[Op::Mul]].concat();
    let less = [Op::Const(-1), Op::Mul, Op::Add];
    let spec = Spec::read(&one_constraint(3, &[&product[..], &product, &less].concat())).unwrap();
    for bits in [42, 43] {
        let witness = vec![vec![1 << bits; 2]; 3];
        let held = if bits == 42 { Ok(()) } else { Err(Refusal::ConstraintWraps { root: 0 }) };
        assert_eq!(witness::check(&spec, &witness), held);
        let refusal = Err(Refusal::ConstraintWraps { root: 0 });
        assert_eq!(plan(&spec, &witness, &plain(Field::Goldilocks)), refusal);
    }
}

#[test]
fn public_cells_are_held_to_the_field_and_their_lookups() {
    let doubled = fixture("fib_doubled_mod_10000");
    let spec = Spec::read(&doubled.spec).unwrap();
    let bounds = plan(&spec, doubled.witness(), &plain(Field::KoalaBear)).unwrap();
    let public = doubled.spec.len() - 3 * 16 * 8;
    let p = Field::KoalaBear.modulus().as_i64();
    for (value, taken) in [(0, true), (-1, false), (p - 1, true), (p, false)] {
        let mut changed = doubled.spec.clone();
        // The second public column is read by nothing that a large value could wrap.
        changed[public + 8 * 16..][..8].copy_from_slice(&i64::to_be_bytes(value));
        let said = Statement::read(&wrapped(&changed, &bounds, Field::KoalaBear));
        let most = (p - 1).into();
        let refusal = Refusal::CellOutOfRange { column: 1, row: 0, value, most };
        assert_eq!(said.err(), (!taken).then_some(refusal));
    }
}

#[test]
fn a_statement_is_all_of_its_bytes() {
    for fixture in fixtures() {
        let spec = Spec::read(&fixture.spec).unwrap();
        let bounds = plan(&spec, fixture.witness(), &plain(Field::Goldilocks)).unwrap();
        let bytes = wrapped(&fixture.spec, &bounds, Field::Goldilocks);
        let digest = Statement::read(&bytes).unwrap().digest;
        for cut in (0..bytes.len()).step_by(1 + bytes.len() / 500) {
            assert!(Statement::read(&bytes[..cut]).is_err(), "{} cut at {cut}", fixture.name);
        }
        // A refusal counts from the first byte, the wrapper's own.
        let at = bytes.len() - 8 * spec.rows() * spec.public.len();
        let wanted = "the public cells and nothing else";
        let longer = Statement::read(&[bytes.as_slice(), &[0]].concat());
        assert_eq!(longer.err(), Some(Refusal::NotAStatement { at, wanted }));
        for at in (0..bytes.len()).step_by(1 + bytes.len() / 500) {
            let mut changed = bytes.clone();
            changed[at] ^= 1;
            let read = Statement::read(&changed);
            assert!(read.is_err() || read.unwrap().digest != digest, "{} at {at}", fixture.name);
        }
    }
}

/// A statement says of its proof that it hides the witness, so no prover may be named beside
/// that which cannot. The field has to be one of the prover's as well.
#[test]
fn a_statement_claims_only_what_its_prover_has() {
    let spec = one_constraint(1, &[Op::Up(0)]);
    for prover in [Prover::Plonky3, Prover::Halo2, Prover::Stwo, Prover::Binius] {
        let fields = [
            Field::Goldilocks,
            Field::KoalaBear,
            Field::Pallas,
            Field::Mersenne31,
            Field::Binary,
        ];
        for field in fields {
            for private in [false, true] {
                let options = Options { field, private, ..Options::default() };
                let bytes = Statement::write(prover, &options, &[Bound::Bits(1)], &spec);
                let own = prover.fields().contains(&field) && (!private || prover.hides());
                assert_eq!(Statement::read(&bytes).is_ok(), own, "{prover:?} {options:?}");
            }
        }
    }
}

/// The header alone can declare a cube of any size, and nothing is reserved for it.
#[test]
fn a_header_that_declares_what_it_does_not_carry_is_refused() {
    for (num_vars, public) in [(20, 1), (20, u32::MAX), (31, 1), (32, 1), (u32::MAX, 1), (0, 0)] {
        let mut bytes = one_constraint(u32::MAX, &[Op::Up(0)]);
        bytes[5..9].copy_from_slice(&num_vars.to_be_bytes());
        bytes[13..17].copy_from_slice(&public.to_be_bytes());
        assert!(Spec::read(&bytes).is_err(), "2^{num_vars} rows of {public} columns");
    }
    assert!(Spec::read(&one_constraint(0, &[Op::Const(0)])).is_err(), "no columns");
    // Each section's count, at the most it can say.
    let bytes = one_constraint(1, &[Op::Up(0)]);
    assert!(Spec::read(&bytes).is_ok());
    for at in [18, 22, 35, 39, 43, 47, 51] {
        let mut bytes = bytes.clone();
        bytes[at..at + 4].copy_from_slice(&[255; 4]);
        assert!(Spec::read(&bytes).is_err(), "the count at byte {at}");
    }
}

/// A permuted pair says its sides hold the same values, which sides of two sizes never do. A
/// prover that compares sums of their powers would not see a zero more on one of them.
#[test]
fn a_pair_of_sides_of_two_sizes_is_refused() {
    let cell = [0u32; 2];
    let pair = |other: &[[u32; 2]]| {
        let sides = [&[cell][..], other].map(|side| {
            let cells = side.iter().flatten().flat_map(|part| part.to_be_bytes());
            [(side.len() as u32).to_be_bytes().to_vec(), cells.collect()].concat()
        });
        // One group over column 0, of one pair, where a spec of one constraint has no group.
        let group =
            [&[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1][..], &sides.concat()].concat();
        let mut bytes = one_constraint(1, &[Op::Up(0)]);
        bytes.splice(43..47, group);
        Spec::read(&bytes)
    };
    assert!(pair(&[cell]).is_ok());
    assert!(matches!(pair(&[cell, cell]), Err(Refusal::NotAStatement { .. })));
}

#[test]
fn a_program_nested_too_deep_is_refused() {
    let nested = |depth: usize| {
        let ops = [vec![Op::Up(0); depth + 1], vec![Op::Add; depth]].concat();
        Spec::read(&one_constraint(1, &ops))
    };
    assert!(nested(1000).is_ok());
    assert!(matches!(nested(1001), Err(Refusal::NotAStatement { at: 22, .. })));
}
