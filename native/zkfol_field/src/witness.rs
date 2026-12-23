//! The reference checker: the rules of a [`Spec`] over the integers, no field in sight.
//!
//! A prover runs it on its own witness first, so a false statement is refused by name and
//! not as a proof that fails.

use std::ops::{Add, Mul};

use ethnum::I256;

use crate::refusal::Rule;
use crate::spec::{eval, Cell, Op, Spec};
use crate::Refusal;

/// Refuse `columns`, the whole trace with its public columns first, unless they are the
/// shape `spec` has and keep every rule of it.
pub fn check(spec: &Spec, columns: &[Vec<i64>]) -> Result<(), Refusal> {
    let rows = spec.rows();
    if columns.len() != spec.num_cols || columns.iter().any(|column| column.len() != rows) {
        return Err(Refusal::WitnessShape { columns: spec.num_cols, rows });
    }
    let violated = |rule, index, row| Err(Refusal::Violated { rule, index, row });

    for lookup in &spec.lookups {
        let outside = |&v: &i64| !(0..1i128 << lookup.width).contains(&i128::from(v));
        if let Some(row) = columns[lookup.column].iter().position(outside) {
            return violated(Rule::Word, lookup.column, row);
        }
    }
    for row in 0..rows - 1 {
        let values = |ops| {
            eval(ops, |op| match (op, spec.source(op)) {
                (Op::Const(k), _) => Exact(Some(k.into())),
                (_, Some(from)) => {
                    let cell = columns[from.column].get(row + from.amount);
                    Exact(Some(cell.map_or(I256::ZERO, |&cell| cell.into())))
                }
                _ => unreachable!("a leaf is a constant or reads a column"),
            })
        };
        let roots = values(spec.program.ops());
        if let Some(root) = roots.iter().position(|value| value.0 != Some(I256::ZERO)) {
            // A factor past `I256` is past every field too, and that is what is wrong then.
            if spec.program.factors(root).any(|factor| values(factor)[0].0.is_none()) {
                return Err(Refusal::ConstraintWraps { root });
            }
            return violated(Rule::Root, root, row);
        }
    }

    let held = |cells: &[Cell]| {
        let mut held: Vec<i128> = cells.iter().map(|&(c, row)| columns[c][row].into()).collect();
        held.sort_unstable();
        held
    };
    let selections = spec.selected.iter().flat_map(|group| {
        let mut values: Vec<i128> = group.values.iter().map(|&v| v.into()).collect();
        values.sort_unstable();
        group.selections.iter().map(move |cells| (cells, values.clone()))
    });
    for (index, (cells, values)) in selections.enumerate() {
        if held(cells) != values {
            return violated(Rule::Selected, index, 0);
        }
    }
    for (index, (one, other)) in spec.permuted.iter().flat_map(|group| &group.pairs).enumerate() {
        if held(one) != held(other) {
            return violated(Rule::Permuted, index, 0);
        }
    }
    for (index, tie) in spec.ties.iter().enumerate() {
        let value = columns[tie.cell.0][tie.cell.1];
        if let Some(row) = columns[tie.target].iter().position(|&v| v != value) {
            return violated(Rule::Tie, index, row);
        }
    }
    for (index, read) in spec.reads.iter().enumerate() {
        let broken = |&row: &usize| {
            let bit = |(k, &column): (usize, &usize)| match columns[column][row] {
                bit @ 0..=1 => Some((bit as usize) << k),
                _ => None,
            };
            let address: Option<usize> = read.bits.iter().enumerate().map(bit).sum();
            address.is_none_or(|at| columns[read.value][at] != columns[read.result][row])
        };
        if let Some(row) = (0..rows).find(broken) {
            return violated(Rule::Read, index, row);
        }
    }
    Ok(())
}

/// An integer, or nothing known once it leaves `I256`. Zero times anything is zero, so a
/// root with a vanishing factor vanishes however large its other factors are.
#[derive(Clone, Copy)]
struct Exact(Option<I256>);

impl Add for Exact {
    type Output = Exact;

    fn add(self, other: Exact) -> Exact {
        Exact(self.0.zip(other.0).and_then(|(a, b)| a.checked_add(b)))
    }
}

impl Mul for Exact {
    type Output = Exact;

    fn mul(self, other: Exact) -> Exact {
        match (self.0, other.0) {
            (Some(I256::ZERO), _) | (_, Some(I256::ZERO)) => Exact(Some(I256::ZERO)),
            (a, b) => Exact(a.zip(b).and_then(|(a, b)| a.checked_mul(b))),
        }
    }
}
