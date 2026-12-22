//! The statement's rules as Plonky3 constraints and lookups.

use std::borrow::Cow;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{Count, InteractionBuilder};
use zkfol_field::{eval, Op, Spec};

use crate::layout::{Down, Held, Layout, Periodic};

#[derive(Clone, Copy)]
pub struct ZkfolAir<'a> {
    pub spec: &'a Spec,
    pub layout: &'a Layout,
}

impl<F: Field> BaseAir<F> for ZkfolAir<'_> {
    fn width(&self) -> usize {
        self.layout.width
    }

    fn num_periodic_columns(&self) -> usize {
        self.layout.periodic.len()
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<F>]> {
        let column = |periodic: &Periodic| periodic.column(self.spec, self.layout.height);
        self.layout.periodic.iter().map(column).collect()
    }

    fn periodic_periods(&self) -> Vec<usize> {
        self.layout.periodic.iter().map(|periodic| periodic.period(self.layout.height)).collect()
    }
}

impl<AB: AirBuilder<F: Field> + InteractionBuilder> Air<AB> for ZkfolAir<'_> {
    fn eval(&self, builder: &mut AB) {
        let layout = self.layout;
        let main = builder.main();
        let periodic = builder.periodic_values().to_vec();
        let cell = |column: usize| -> AB::Expr { main.current_slice()[column].into() };
        let next = |column: usize| -> AB::Expr { main.next_slice()[column].into() };
        let known = |column: usize| -> AB::Expr { periodic[column].into() };
        let power = |bits: u32| AB::Expr::from(AB::F::from_u64(1 << bits));

        // Every root vanishes on every row of the trace but the last.
        let roots = eval(self.spec.program.ops(), |op| match op {
            Op::Up(column) => cell(column),
            Op::Down(shift) => match layout.downs[shift] {
                Down::Next(column) => next(column),
                Down::Copy(column) => cell(column),
            },
            Op::Const(k) => AB::Expr::from(AB::F::from_i64(k)),
            Op::Add | Op::Mul => unreachable!("not a leaf"),
        });
        for root in roots {
            match layout.gate {
                Some(gate) => builder.assert_zero(known(gate) * root),
                None => builder.when_transition().assert_zero(root),
            }
        }

        // Every cell is within its bound, on every row.
        for (column, &cells) in layout.public.iter().enumerate() {
            builder.assert_eq(cell(column), known(cells));
        }
        for &column in &layout.booleans {
            builder.assert_bool(cell(column));
        }
        for table in &layout.tables {
            let bus = format!("range {}", table.bits);
            for query in &table.queries {
                let limbs = query.limbs.iter().map(|&(limb, shift)| cell(limb) * power(shift));
                let lowest = limbs.fold(cell(query.column), |rest, limb| rest - limb);
                builder.push_interaction(&bus, [lowest], 1);
            }
            let counts = Count::provided(-cell(table.counts));
            builder.push_interaction(&bus, [known(table.entries)], counts);
        }

        // A copy is zero past the end, and elsewhere a cell of its source, `amount` rows on:
        // both sides name every row once, so each is matched to its own.
        for copy in &layout.copies {
            let bus = format!("copy {}", copy.column);
            let from = known(copy.row) + AB::Expr::from(AB::F::from_usize(copy.amount));
            let (reads, cells) = (known(copy.reads), known(copy.cells));
            builder.assert_zero((AB::Expr::ONE - reads.clone()) * cell(copy.column));
            builder.push_interaction(&bus, [from, cell(copy.column)], Count::bounded(reads, 1));
            let source = [known(copy.row), cell(copy.source)];
            builder.push_interaction(&bus, source, Count::bounded(-cells, 1));
        }

        // A read's address and result are a row of the column it reads and the cell there.
        for memory in &layout.memories {
            let bus = format!("memory {}", memory.value);
            for (bits, result) in &memory.reads {
                let bits = bits.iter().zip(0..).map(|(&bit, k)| cell(bit) * power(k));
                let address =
                    bits.reduce(|sum, bit| sum + bit).expect("a trace has an address bit");
                builder.push_interaction(&bus, [address, cell(*result)], 1);
            }
            let counts = Count::provided(-cell(memory.counts));
            builder.push_interaction(&bus, [known(memory.row), cell(memory.value)], counts);
        }

        // Each multiset claim holds the same values on both of its sides.
        for (group, messages) in layout.multisets.iter().enumerate() {
            let bus = format!("multiset {group}");
            for message in messages {
                let held = match message.held {
                    Held::Cell(column) => cell(column),
                    Held::Value(column) => known(column),
                };
                let flag = known(message.flag);
                let count = Count::bounded(if message.sent { flag } else { -flag }, 1);
                builder.push_interaction(&bus, [known(message.claim), held], count);
            }
        }

        // A tied cell is the one value its target holds.
        for &column in &layout.constants {
            builder.when_transition().assert_eq(next(column), cell(column));
        }
        for &(column, row, target) in &layout.ties {
            builder.assert_zero(known(row) * (cell(column) - cell(target)));
        }
    }
}
