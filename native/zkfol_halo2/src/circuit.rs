//! The statement's rules as a halo2 circuit.
//!
//! The trace's columns stand in the circuit's first rows, a public one as an instance column
//! and any other as an advice column. A shift is the column itself, read some rows on, and
//! past the end of the trace that is a tail of zeros.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::{Add, Mul};
use std::sync::Arc;

use halo2_proofs::circuit::{AssignedCell, Layouter, Region, SimpleFloorPlanner, Value};
use halo2_proofs::plonk::{
    Advice, Any, Circuit, Column, ConstraintSystem, Error, Expression, Fixed, Instance,
    TableColumn, VirtualCells,
};
use halo2_proofs::poly::Rotation;
use zkfol_field::trace::limb;
use zkfol_field::{eval, Cell, Op};

use crate::layout::{Held, Layout};
use crate::F;

thread_local! {
    /// The layout to configure for. halo2 asks a circuit for its columns by its type alone.
    static LAID: RefCell<Option<Arc<Layout>>> = const { RefCell::new(None) };
}

/// Every rule of a statement, on the `cells` of a trace, or on none for the keys.
#[derive(Clone)]
pub struct Rules<'a> {
    pub layout: Arc<Layout>,
    pub cells: Option<&'a [Vec<i64>]>,
}

/// A multiset claim takes a row for everything its two sides hold. The sums of the first
/// powers, one side less the other, end at zero, as many of them as a side holds values.
/// Then the sides are the same multiset, by Newton's identities, in a field so large.
#[derive(Clone)]
struct Multisets {
    /// The value, and its powers from the second up.
    powers: Vec<Column<Advice>>,
    /// The sum of each power up to this row.
    sums: Vec<Column<Advice>>,
    /// One on a claim's first row, on its other rows, and on its last.
    first: Column<Fixed>,
    rest: Column<Fixed>,
    last: Column<Fixed>,
    /// One on the first side and minus one on the second.
    sign: Column<Fixed>,
    /// One where the statement gives the value, and the value.
    given: Column<Fixed>,
    value: Column<Fixed>,
}

#[derive(Clone)]
pub struct Config {
    cells: Vec<Column<Any>>,
    /// One on every row of the trace but the last.
    roots: Column<Fixed>,
    /// One on every row of the trace.
    trace: Column<Fixed>,
    /// One on the tail.
    tail: Column<Fixed>,
    /// One on a single row.
    rows: BTreeMap<usize, Column<Fixed>>,
    /// A width, beside a number of that many bits.
    table: [TableColumn; 2],
    /// The limbs above the lowest of every range check, each with its shift.
    limbs: Vec<Vec<(Column<Advice>, u32)>>,
    /// For a column read from, a column for each of its cells that holds it on every row.
    memories: BTreeMap<usize, Vec<Column<Advice>>>,
    multisets: Multisets,
}

impl<'a> Rules<'a> {
    /// Configure for `layout` from here on, on this thread.
    pub fn lay(layout: &Arc<Layout>) {
        LAID.set(Some(layout.clone()));
    }

    /// The constraints of `layout`, which is not laid any longer.
    pub fn configured(layout: &Arc<Layout>) -> ConstraintSystem<F> {
        let mut system = ConstraintSystem::default();
        Rules::lay(layout);
        Rules::configure(&mut system);
        LAID.set(None);
        system
    }

    fn cell(&self, column: usize, row: usize) -> Value<F> {
        self.cells.map_or(Value::unknown(), |cells| Value::known(element(cells[column][row])))
    }
}

impl Circuit<F> for Rules<'_> {
    type Config = Config;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Rules { layout: self.layout.clone(), cells: None }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Config {
        let layout = LAID.with_borrow(|laid| laid.clone().expect("a layout is laid first"));
        let spec = &layout.spec;
        let cells: Vec<Column<Any>> = (0..spec.num_cols)
            .map(|column| match column < spec.public.len() {
                true => meta.instance_column().into(),
                false => meta.advice_column().into(),
            })
            .collect();
        // halo2 looks a query up among all the others, so each of them is asked for once.
        let asked: RefCell<HashMap<(usize, usize), Expression<F>>> = RefCell::default();
        let read = |m: &mut VirtualCells<'_, F>, column: usize, on: usize| {
            let query = || m.query_any(cells[column], Rotation(on as i32));
            asked.borrow_mut().entry((column, on)).or_insert_with(query).clone()
        };
        let cell = |m: &mut VirtualCells<'_, F>, column| read(m, column, 0);
        let next = |m: &mut VirtualCells<'_, F>, column| read(m, column, 1);
        let [roots, trace, tail] = [(); 3].map(|()| meta.fixed_column());
        let rows: BTreeMap<usize, Column<Fixed>> =
            layout.marked.iter().map(|&row| (row, meta.fixed_column())).collect();

        // Every root vanishes on every row of the trace but the last.
        gate(meta, "roots", roots, |m| {
            let roots = eval(spec.program.ops(), |op| match (op, spec.source(op)) {
                (Op::Const(k), _) => Nested(constant(k), 1),
                (_, Some(shift)) => Nested(read(m, shift.column, shift.amount), 1),
                _ => unreachable!("a leaf is a constant or reads a column"),
            });
            roots.into_iter().map(|Nested(root, _)| root).collect()
        });
        // An instance column is zero past the trace by itself.
        let shifted: BTreeSet<usize> = spec.shifts.iter().map(|shift| shift.column).collect();
        gate(meta, "tail", tail, |m| {
            let private = shifted.range(spec.public.len()..);
            private.map(|&column| cell(m, column)).collect()
        });

        // Every cell is within its bound, on every row of the trace. A lookup holds on the
        // rows past it too, where the cells are zeros.
        gate(meta, "bits", trace, |m| {
            let bits = layout.booleans.iter().map(|&column| cell(m, column));
            bits.map(|bit| bit.clone() * (bit - constant(1))).collect()
        });
        let table = [(); 2].map(|()| meta.lookup_table_column());
        let limbs = layout.ranges.iter().map(|&(column, bits)| {
            let shifts = (layout.limb..bits).step_by(layout.limb as usize);
            let limbs: Vec<(Column<Advice>, u32)> =
                shifts.map(|shift| (meta.advice_column(), shift)).collect();
            let mut held = |bits: u32, number: &dyn Fn(&mut VirtualCells<'_, F>) -> _| {
                let bits = bits.min(layout.limb);
                meta.lookup(|m| vec![(constant(bits.into()), table[0]), (number(m), table[1])]);
            };
            for &(limb, shift) in &limbs {
                held(bits - shift, &|m| m.query_advice(limb, Rotation::cur()));
            }
            held(bits, &|m| {
                limbs.iter().fold(cell(m, column), |rest, &(limb, shift)| {
                    let weight = Expression::Constant(F::from(1 << shift));
                    rest - m.query_advice(limb, Rotation::cur()) * weight
                })
            });
            limbs
        });
        let limbs = limbs.collect();

        // A tied cell is the one value its target holds.
        let targets: BTreeSet<usize> = spec.ties.iter().map(|tie| tie.target).collect();
        gate(meta, "targets", roots, |m| {
            targets.iter().map(|&target| next(m, target) - cell(m, target)).collect()
        });
        for tie in &spec.ties {
            let (column, row) = tie.cell;
            gate(meta, "ties", rows[&row], |m| vec![cell(m, column) - cell(m, tie.target)]);
        }

        // A read is the sum of the cells it could read, each times what is one at its address
        // and zero at every other.
        let memory = |&value| (value, (0..spec.rows()).map(|_| meta.advice_column()).collect());
        let memories: BTreeMap<usize, Vec<Column<Advice>>> =
            layout.read.iter().map(memory).collect();
        for (&value, memory) in &memories {
            gate(meta, "memory", roots, |m| {
                let moved = memory.iter().map(|&at| {
                    m.query_advice(at, Rotation::next()) - m.query_advice(at, Rotation::cur())
                });
                moved.collect()
            });
            for (row, &at) in memory.iter().enumerate() {
                gate(meta, "memory cell", rows[&row], |m| {
                    vec![m.query_advice(at, Rotation::cur()) - cell(m, value)]
                });
            }
        }
        for read in &spec.reads {
            gate(meta, "read", trace, |m| {
                let bits: Vec<_> = read.bits.iter().map(|&bit| cell(m, bit)).collect();
                let cells = memories[&read.value].iter().enumerate().map(|(row, &at)| {
                    let at = m.query_advice(at, Rotation::cur());
                    bits.iter().enumerate().fold(at, |at, (k, bit)| match row >> k & 1 {
                        1 => at * bit.clone(),
                        _ => at * (constant(1) - bit.clone()),
                    })
                });
                let sum = cells.reduce(|sum, cell| sum + cell).expect("a trace has a row");
                vec![cell(m, read.result) - sum]
            });
        }

        // The two sides of every multiset claim hold the same values.
        let [first, rest, last, sign, given, value] = [(); 6].map(|()| meta.fixed_column());
        let multisets = Multisets {
            powers: (0..layout.held).map(|_| meta.advice_column()).collect(),
            sums: (0..layout.held).map(|_| meta.advice_column()).collect(),
            first,
            rest,
            last,
            sign,
            given,
            value,
        };
        if let Some(&held) = multisets.powers.first() {
            meta.enable_equality(held);
            for &column in &layout.claimed {
                meta.enable_equality(cells[column]);
            }
            let Multisets { powers, sums, .. } = &multisets;
            gate(meta, "given", given, |m| {
                vec![m.query_advice(held, Rotation::cur()) - m.query_fixed(value)]
            });
            for (first_row, on) in [(true, first), (false, rest)] {
                gate(meta, "sums", on, |m| {
                    let sign = m.query_fixed(sign);
                    let held = m.query_advice(held, Rotation::cur());
                    let mut below = constant(1);
                    let rows = powers.iter().zip(sums).flat_map(|(&power, &sum)| {
                        let power = m.query_advice(power, Rotation::cur());
                        let raised = std::mem::replace(&mut below, power.clone()) * held.clone();
                        let before = match first_row {
                            true => constant(0),
                            false => m.query_advice(sum, Rotation::prev()),
                        };
                        let sum = m.query_advice(sum, Rotation::cur());
                        [power.clone() - raised, sum - before - sign.clone() * power]
                    });
                    rows.collect()
                });
            }
            gate(meta, "balance", last, |m| {
                sums.iter().map(|&sum| m.query_advice(sum, Rotation::cur())).collect()
            });
        }

        Config { cells, roots, trace, tail, rows, table, limbs, memories, multisets }
    }

    fn synthesize(&self, config: Config, mut layouter: impl Layouter<F>) -> Result<(), Error> {
        let layout = &*self.layout;
        let rows = layout.spec.rows();
        layouter.assign_table(
            || "ranges",
            |mut table| {
                let widths = layout.widths(layout.limb);
                let numbers = widths
                    .iter()
                    .flat_map(|&bits| (0..1i64 << bits).map(move |n| [bits.into(), n]));
                // halo2 takes no empty table, and one row of zeros is what an unused one holds.
                let numbers = numbers.chain(widths.is_empty().then_some([0, 0]));
                for (row, entry) in numbers.enumerate() {
                    for (column, number) in config.table.into_iter().zip(entry) {
                        table.assign_cell(|| "entry", column, row, || known(number))?;
                    }
                }
                Ok(())
            },
        )?;
        layouter.assign_region(
            || "trace",
            |mut region| {
                let mut mark = |column: Column<Fixed>, rows: std::ops::Range<usize>| {
                    rows.into_iter().try_for_each(|row| {
                        region.assign_fixed(|| "mark", column, row, || known(1)).map(|_| ())
                    })
                };
                mark(config.roots, 0..rows - 1)?;
                mark(config.trace, 0..rows)?;
                mark(config.tail, rows..rows + layout.tail)?;
                for (&row, &column) in &config.rows {
                    mark(column, row..row + 1)?;
                }

                let claimed = layout.claims.iter().flatten().flatten();
                let claimed: BTreeSet<Cell> = claimed
                    .filter_map(|held| match *held {
                        Held::Cell(cell) => Some(cell),
                        Held::Value(_) => None,
                    })
                    .collect();
                let mut kept: HashMap<Cell, AssignedCell<F, F>> = HashMap::new();
                for (column, &own) in config.cells.iter().enumerate() {
                    let Ok(own) = Column::<Advice>::try_from(own) else { continue };
                    for row in 0..rows {
                        let cell = region.assign_advice(
                            || "cell",
                            own,
                            row,
                            || self.cell(column, row),
                        )?;
                        if claimed.contains(&(column, row)) {
                            kept.insert((column, row), cell);
                        }
                    }
                }
                for (&(column, _), limbs) in layout.ranges.iter().zip(&config.limbs) {
                    for (k, &(own, shift)) in limbs.iter().enumerate() {
                        let next = limbs.get(k + 1).map(|next| next.1);
                        for row in 0..rows {
                            let part = self.cells.map_or(Value::unknown(), |cells| {
                                known(limb(cells[column][row], shift, next))
                            });
                            region.assign_advice(|| "limb", own, row, || part)?;
                        }
                    }
                }
                for (&value, memory) in &config.memories {
                    for (at, &column) in memory.iter().enumerate() {
                        for row in 0..rows {
                            region.assign_advice(
                                || "memory",
                                column,
                                row,
                                || self.cell(value, at),
                            )?;
                        }
                    }
                }
                self.claims(&config, &mut region, &kept)
            },
        )
    }
}

impl Rules<'_> {
    /// The rows of the multiset claims, one after the other.
    fn claims(
        &self,
        config: &Config,
        region: &mut Region<'_, F>,
        kept: &HashMap<Cell, AssignedCell<F, F>>,
    ) -> Result<(), Error> {
        let own = &config.multisets;
        let mut row = 0;
        for [one, other] in &self.layout.claims {
            let count = one.len() + other.len();
            let mut sums = vec![known(0); own.sums.len()];
            let sides =
                one.iter().map(|held| (1, held)).chain(other.iter().map(|held| (-1, held)));
            for (at, (sign, held)) in sides.enumerate() {
                region.assign_fixed(|| "sign", own.sign, row, || known(sign))?;
                let on = if at == 0 { own.first } else { own.rest };
                region.assign_fixed(|| "row", on, row, || known(1))?;
                if at + 1 == count {
                    region.assign_fixed(|| "last", own.last, row, || known(1))?;
                }
                let held = match *held {
                    Held::Cell(cell) => {
                        match Column::<Instance>::try_from(config.cells[cell.0]) {
                            Ok(public) => region.assign_advice_from_instance(
                                || "public cell",
                                public,
                                cell.1,
                                own.powers[0],
                                row,
                            )?,
                            Err(_) => {
                                kept[&cell].copy_advice(|| "cell", region, own.powers[0], row)?
                            }
                        }
                    }
                    Held::Value(value) => {
                        let value = Value::known(F::from(value));
                        region.assign_fixed(|| "given", own.given, row, || known(1))?;
                        region.assign_fixed(|| "value", own.value, row, || value)?;
                        region.assign_advice(|| "value", own.powers[0], row, || value)?
                    }
                };
                let held = held.value().copied();
                let mut power = held;
                for (k, (&raised, &sum)) in own.powers.iter().zip(&own.sums).enumerate() {
                    if k > 0 {
                        power = power * held;
                        region.assign_advice(|| "power", raised, row, || power)?;
                    }
                    sums[k] = sums[k] + power * known(sign);
                    region.assign_advice(|| "sum", sum, row, || sums[k])?;
                }
                row += 1;
            }
        }
        Ok(())
    }
}

/// An expression, and how many columns of values halo2 holds at once to work it out. It holds
/// the left side of a sum or a product while it works out the right one, so what takes more of
/// them goes left.
struct Nested(Expression<F>, usize);

impl Nested {
    fn beside(self, other: Nested) -> [Nested; 2] {
        if self.1 < other.1 {
            [other, self]
        } else {
            [self, other]
        }
    }
}

impl Add for Nested {
    type Output = Nested;

    fn add(self, other: Nested) -> Nested {
        let [left, right] = self.beside(other);
        Nested(left.0 + right.0, left.1.max(right.1 + 1))
    }
}

impl Mul for Nested {
    type Output = Nested;

    fn mul(self, other: Nested) -> Nested {
        let [left, right] = self.beside(other);
        Nested(left.0 * right.0, left.1.max(right.1 + 1))
    }
}

/// Hold `constraints` to zero on the rows where `on` is one. halo2 takes no gate of none.
fn gate(
    meta: &mut ConstraintSystem<F>,
    name: &'static str,
    on: Column<Fixed>,
    constraints: impl FnOnce(&mut VirtualCells<'_, F>) -> Vec<Expression<F>>,
) {
    meta.create_gate(name, |m| {
        let on = m.query_fixed(on);
        let mut held = constraints(m);
        if held.is_empty() {
            held.push(constant(0));
        }
        held.into_iter().map(|constraint| on.clone() * constraint).collect::<Vec<_>>()
    });
}

/// A cell as an element of the field, one below zero counting back from the modulus.
pub fn element(cell: i64) -> F {
    match cell < 0 {
        true => -F::from(cell.unsigned_abs()),
        false => F::from(cell.unsigned_abs()),
    }
}

fn known(number: i64) -> Value<F> {
    Value::known(element(number))
}

fn constant(number: i64) -> Expression<F> {
    Expression::Constant(element(number))
}
