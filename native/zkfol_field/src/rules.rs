//! The statement's rules, as constraints on the rows of one trace and lookups between them.
//!
//! [`Layout`] says which columns there are. Here is what holds of them, stated once for the
//! proof systems that check a trace row by row and balance messages between its rows, Plonky3
//! and Stwo: each says what a cell is to it, and takes the constraints and the messages as
//! they come. halo2 has arguments of its own for the rest, so its circuit states the rules anew.

use std::ops::{Add, Mul, Sub};

use crate::layout::{Down, Held, Layout};
use crate::{eval, Op, Spec};

/// The messages that have to balance among themselves, those sent against those received.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bus {
    /// The numbers of so many bits.
    Range(u32),
    /// The cells of a copied column, by the column of the copy.
    Copy(usize),
    /// The cells of a column that is read from, by the column.
    Memory(usize),
    /// One multiset group, counted from the first.
    Multiset(usize),
}

/// How often a row sends or receives a message.
#[derive(Clone, Copy, Debug)]
pub enum Times {
    /// Once on every row.
    Always,
    /// Once on the rows where this periodic column is one, and not on the others.
    Where(usize),
    /// As often as this committed column says.
    Counted(usize),
}

/// A proof system at one row of the trace.
pub trait Row {
    type Value: Clone
        + Add<Output = Self::Value>
        + Sub<Output = Self::Value>
        + Mul<Output = Self::Value>;

    /// A committed column, on this row and on the next.
    fn cell(&self, column: usize) -> Self::Value;
    fn next(&self, column: usize) -> Self::Value;
    /// A periodic column, on this row.
    fn known(&self, column: usize) -> Self::Value;
    fn number(&self, number: i64) -> Self::Value;

    /// `value` is zero on every row.
    fn zero(&mut self, value: Self::Value);
    /// `value` is zero on every row of the statement's trace but the last.
    fn zero_but_last(&mut self, value: Self::Value);
    /// A committed column holds one value on every row of the statement's trace.
    fn constant(&mut self, column: usize);
    fn send(&mut self, bus: Bus, message: Vec<Self::Value>, times: Times);
    fn receive(&mut self, bus: Bus, message: Vec<Self::Value>, times: Times);
}

/// State every rule of `spec`, as `layout` lays it out, at one `row`.
pub fn state<R: Row>(spec: &Spec, layout: &Layout, row: &mut R) {
    // Every root vanishes on every row of the trace but the last.
    let roots = eval(spec.program.ops(), |op| match op {
        Op::Up(column) => row.cell(column),
        Op::Down(shift) => match layout.downs[shift] {
            Down::Next(column) => row.next(column),
            Down::Copy(column) => row.cell(column),
        },
        Op::Const(k) => row.number(k),
        Op::Add | Op::Mul => unreachable!("not a leaf"),
    });
    roots.into_iter().for_each(|root| row.zero_but_last(root));

    // Every cell is within its bound, on every row.
    for (column, &cells) in layout.public.iter().enumerate() {
        row.zero(row.cell(column) - row.known(cells));
    }
    for &column in &layout.booleans {
        row.zero(row.cell(column) * (row.cell(column) - row.number(1)));
    }
    for table in &layout.tables {
        let bus = Bus::Range(table.bits);
        for query in &table.queries {
            let limbs = query.limbs.iter();
            let lowest = limbs.fold(row.cell(query.column), |rest, &(limb, shift)| {
                rest - row.cell(limb) * row.number(1 << shift)
            });
            row.send(bus, vec![lowest], Times::Always);
        }
        row.receive(bus, vec![row.known(table.entries)], Times::Counted(table.counts));
    }

    // A copy is zero past the end, and elsewhere a cell of its source, `amount` rows on:
    // both sides name every row once, so each is matched to its own.
    for copy in &layout.copies {
        let bus = Bus::Copy(copy.column);
        let from = row.known(copy.row) + row.number(copy.amount as i64);
        row.zero((row.number(1) - row.known(copy.reads)) * row.cell(copy.column));
        row.send(bus, vec![from, row.cell(copy.column)], Times::Where(copy.reads));
        let source = vec![row.known(copy.row), row.cell(copy.source)];
        row.receive(bus, source, Times::Where(copy.cells));
    }

    // A read's address and result are a row of the column it reads and the cell there.
    for memory in &layout.memories {
        let bus = Bus::Memory(memory.value);
        for (bits, result) in &memory.reads {
            let bits = bits.iter().enumerate();
            let bits = bits.map(|(k, &bit)| row.cell(bit) * row.number(1 << k));
            let address = bits.reduce(|sum, bit| sum + bit).expect("a trace has an address bit");
            row.send(bus, vec![address, row.cell(*result)], Times::Always);
        }
        let cells = vec![row.known(memory.row), row.cell(memory.value)];
        row.receive(bus, cells, Times::Counted(memory.counts));
    }

    // Each multiset claim holds the same values on both of its sides.
    for (group, messages) in layout.multisets.iter().enumerate() {
        for message in messages {
            let held = match message.held {
                Held::Cell(column) => row.cell(column),
                Held::Value(column) => row.known(column),
            };
            let (bus, held) = (Bus::Multiset(group), vec![row.known(message.claim), held]);
            match message.sent {
                true => row.send(bus, held, Times::Where(message.flag)),
                false => row.receive(bus, held, Times::Where(message.flag)),
            }
        }
    }

    // A tied cell is the one value its target holds.
    layout.constants.iter().for_each(|&column| row.constant(column));
    for &(column, at, target) in &layout.ties {
        row.zero(row.known(at) * (row.cell(column) - row.cell(target)));
    }
}
