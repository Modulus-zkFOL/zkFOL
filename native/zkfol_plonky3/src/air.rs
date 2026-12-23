//! The statement's rules as Plonky3 constraints and lookups.

use std::borrow::Cow;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_lookup::{Count, InteractionBuilder};
use zkfol_field::layout::{Layout, Periodic};
use zkfol_field::rules::{state, Bus, Row, Times};
use zkfol_field::Spec;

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
        let column =
            |periodic: &Periodic| periodic.column(self.spec, self.layout.height, F::from_i128);
        self.layout.periodic.iter().map(column).collect()
    }

    fn periodic_periods(&self) -> Vec<usize> {
        self.layout.periodic.iter().map(|periodic| periodic.period(self.layout.height)).collect()
    }
}

impl<AB: AirBuilder<F: Field> + InteractionBuilder> Air<AB> for ZkfolAir<'_> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let known = builder.periodic_values().iter().map(|&value| value.into()).collect();
        let row = &mut AirRow {
            cells: main.current_slice().iter().map(|&cell| cell.into()).collect(),
            nexts: main.next_slice().iter().map(|&cell| cell.into()).collect(),
            known,
            gate: self.layout.gate,
            builder,
        };
        state(self.spec, self.layout, row);
    }
}

/// One row of the trace, as the builder has it.
struct AirRow<'a, AB: AirBuilder> {
    cells: Vec<AB::Expr>,
    nexts: Vec<AB::Expr>,
    known: Vec<AB::Expr>,
    /// The rows of the statement's trace but the last, where those are not every row but the last.
    gate: Option<usize>,
    builder: &'a mut AB,
}

impl<AB: AirBuilder<F: Field> + InteractionBuilder> AirRow<'_, AB> {
    fn push(&mut self, bus: Bus, message: Vec<AB::Expr>, count: Count<AB::Expr>) {
        self.builder.push_interaction(&format!("{bus:?}"), message, count);
    }
}

impl<AB: AirBuilder<F: Field> + InteractionBuilder> Row for AirRow<'_, AB> {
    type Value = AB::Expr;

    fn cell(&self, column: usize) -> AB::Expr {
        self.cells[column].clone()
    }

    fn next(&self, column: usize) -> AB::Expr {
        self.nexts[column].clone()
    }

    fn known(&self, column: usize) -> AB::Expr {
        self.known[column].clone()
    }

    fn number(&self, number: i64) -> AB::Expr {
        AB::F::from_i64(number).into()
    }

    fn zero(&mut self, value: AB::Expr) {
        self.builder.assert_zero(value);
    }

    fn zero_but_last(&mut self, value: AB::Expr) {
        match self.gate {
            Some(gate) => self.builder.assert_zero(self.known[gate].clone() * value),
            None => self.builder.when_transition().assert_zero(value),
        }
    }

    fn constant(&mut self, column: usize) {
        let (cell, next) = (self.cell(column), self.next(column));
        self.builder.when_transition().assert_eq(next, cell);
    }

    fn send(&mut self, bus: Bus, message: Vec<AB::Expr>, times: Times) {
        let count = match times {
            Times::Always => Count::bounded(AB::Expr::ONE, 1),
            Times::Where(flag) => Count::bounded(self.known(flag), 1),
            Times::Counted(_) => unreachable!("what is counted is received"),
        };
        self.push(bus, message, count);
    }

    fn receive(&mut self, bus: Bus, message: Vec<AB::Expr>, times: Times) {
        let count = match times {
            Times::Always => Count::bounded(-AB::Expr::ONE, 1),
            Times::Where(flag) => Count::bounded(-self.known(flag), 1),
            Times::Counted(counts) => Count::provided(-self.cell(counts)),
        };
        self.push(bus, message, count);
    }
}
