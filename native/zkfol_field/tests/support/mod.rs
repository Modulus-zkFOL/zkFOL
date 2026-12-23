//! The statements and the forged traces that every field prover is tested against.
//!
//! `fixtures/<name>.stmt` is a statement as `Zkfol.Uair.Wire` writes it, with one constraint
//! per conjunct and a selector per clause, and `<name>.cells` is its trace, a line to a
//! column. `fixtures/forged` changes those traces so that each breaks a rule, a line to a
//! forgery: the statement, the field it is for, its name, and its edits. `c4.0=7` sets
//! column 4 at row 0 to 7, and `d5.0=2` claims that shift 5 reads 2 at row 0, which only a
//! prover that commits its shifts can do. The forgeries are:
//!
//! - `cell_plus_one`: a cell a constraint reads, off by one;
//! - `selector_flip`: a clause selector moved to a clause that does not hold;
//! - `shift_desync`: a shifted value that is not its source's;
//! - `slack_below_zero`: the sides of a comparison that fails, with what is between them
//!   negative, so that only the range of a natural refuses it;
//! - `forged_remainder`: `x mod m` as `r + m` with the quotient one less and the slack below
//!   zero, the same;
//! - `wrong_quotient`: `x mod m` as another remainder, with the quotient that makes up for it
//!   modulo the field's prime, so that only the quotient's bound refuses it;
//! - `wrong_read`: a composed read's result off by one, where no constraint reads it;
//! - `wrong_multiset`: a cell of a selection set to another of its values.

// Each test that includes this module uses its own part of it.
#![allow(dead_code)]

use zkfol_field::{Field, Op};

/// A statement and its trace.
#[derive(Clone)]
pub struct Fixture {
    pub name: &'static str,
    pub spec: Vec<u8>,
    /// The whole trace, public columns first.
    pub cells: Vec<Vec<i64>>,
}

impl Fixture {
    /// The columns after the public ones, whose number the statement gives at byte 13.
    pub fn witness(&self) -> &[Vec<i64>] {
        let public = u32::from_be_bytes(self.spec[13..17].try_into().unwrap());
        &self.cells[public as usize..]
    }
}

macro_rules! fixtures {
    ($($name:literal),*) => {
        vec![$(Fixture {
            name: $name,
            spec: include_bytes!(concat!("fixtures/", $name, ".stmt")).to_vec(),
            cells: include_str!(concat!("fixtures/", $name, ".cells"))
                .lines()
                .map(|line| line.split(' ').map(|cell| cell.parse().unwrap()).collect())
                .collect(),
        }),*]
    };
}

/// Every statement, the smallest of the register machines included. `pick` has no lookups.
pub fn fixtures() -> Vec<Fixture> {
    let mut fixtures = fixtures![
        "bounds_42",
        "fib_doubled_mod_10000",
        "fib_regs_89",
        "hopped_64",
        "paid_2p40",
        "pick",
        "power_2p32",
        "sudoku_9x9"
    ];
    fixtures.push(regs_mod("regs_mod_1000", 1000));
    fixtures
}

pub fn fixture(name: &str) -> Fixture {
    fixtures().into_iter().find(|fixture| fixture.name == name).unwrap()
}

/// The `n`-th Fibonacci number modulo 7919 on registers, one row to a step. The statement is
/// the committed one, with its length and its one long shift set for `n`.
pub fn regs_mod(name: &'static str, n: usize) -> Fixture {
    const M: i64 = 7919;
    let rows = n.next_power_of_two();
    let mut spec = include_bytes!("fixtures/regs_mod_1000.stmt").to_vec();
    spec[5..9].copy_from_slice(&rows.ilog2().to_be_bytes());
    spec[74..78].copy_from_slice(&((rows - n + 1) as u32).to_be_bytes());

    // The index, the number and the one before it, the quotient, the clause's flag, and what
    // the index and the number are short of their bounds. The last rows are the base case.
    let mut steps = vec![[1, 1, 1, 0, 1, 0, M - 2]; rows];
    for row in (0..n - 1).rev() {
        let [index, number, before, ..] = steps[row + 1];
        let sum = number + before;
        steps[row] = [index + 1, sum % M, number, sum / M, 1, index - 1, M - 1 - sum % M];
    }
    let column = |cell: &dyn Fn(usize) -> i64| (0..rows).map(cell).collect::<Vec<i64>>();
    let mut cells: Vec<_> = (0..7).map(|k| column(&|row| steps[row][k])).collect();
    let step = |row: usize| i64::from(row < n - 1);
    cells.extend([column(&|row| steps[row][0]), column(&|_| 1), column(&|_| 0)]);
    cells.extend([column(&|row| 1 - step(row)), column(&step)]);
    Fixture { name, spec, cells }
}

/// The spec of one constraint over private columns of two rows.
pub fn one_constraint(columns: u32, ops: &[Op]) -> Vec<u8> {
    let mut bytes = b"ZKFS\x02".to_vec();
    [1, columns, 0].iter().for_each(|n: &u32| bytes.extend(n.to_be_bytes()));
    bytes.extend([0; 5]);
    bytes.extend((ops.len() as u32).to_be_bytes());
    for op in ops {
        let (op, arg) = match *op {
            Op::Up(column) => (0, column as i64),
            Op::Down(shift) => (1, shift as i64),
            Op::Const(k) => (2, k),
            Op::Add => (3, 0),
            Op::Mul => (4, 0),
        };
        bytes.push(op);
        bytes.extend(arg.to_be_bytes());
    }
    bytes.extend([0; 20]);
    bytes
}

/// A trace that breaks a rule.
pub struct Forged {
    pub statement: &'static str,
    /// The field it was made for, or every field.
    pub field: Option<Field>,
    pub forgery: &'static str,
    /// Cells to set: column, row, value.
    pub cells: Vec<(usize, usize, i64)>,
    /// Shifted values to claim: shift, row, value.
    pub shifts: Vec<(usize, usize, i64)>,
}

impl Forged {
    pub fn is_for(&self, field: Field) -> bool {
        self.field.is_none_or(|own| own == field)
    }

    /// `fixture`'s trace with the cells set.
    pub fn applied(&self, fixture: &Fixture) -> Vec<Vec<i64>> {
        let mut cells = fixture.cells.clone();
        self.cells.iter().for_each(|&(column, row, value)| cells[column][row] = value);
        cells
    }
}

pub fn forged() -> Vec<Forged> {
    include_str!("fixtures/forged").lines().map(forgery).collect()
}

fn forgery(line: &'static str) -> Forged {
    let mut words = line.split(' ');
    let [statement, field, forgery] = [(); 3].map(|()| words.next().unwrap());
    let edit = |edit: &str| {
        let (cell, value) = edit[1..].split_once('=').unwrap();
        let (column, row) = cell.split_once('.').unwrap();
        (column.parse().unwrap(), row.parse().unwrap(), value.parse().unwrap())
    };
    let (cells, shifts): (Vec<&str>, Vec<&str>) = words.partition(|edit| edit.starts_with('c'));
    Forged {
        statement,
        field: match field {
            "goldilocks" => Some(Field::Goldilocks),
            "koalabear" => Some(Field::KoalaBear),
            _ => None,
        },
        forgery,
        cells: cells.into_iter().map(edit).collect(),
        shifts: shifts.into_iter().map(edit).collect(),
    }
}
