//! The compiler's statement: the `ZKFS` bytes `Zkfol.Uair.Wire` writes, version 2.
//!
//! The format is documented there. A trace has `2^num_vars` rows, and its first columns are
//! public, their cells in the statement. What a statement claims of a trace:
//!
//! - every root of the program vanishes on every row but the last;
//! - every cell of a Word column lies in `[0, 2^width)`;
//! - every selection of a Selected group holds exactly the group's multiset, and in every
//!   pair of a Permuted group the second selection is a permutation of the first;
//! - a tied cell equals every cell of its target column;
//! - a composed read's address bits are Boolean and `result(x) = value(address(x))`, the
//!   address spelled low bit first.
//!
//! The last four hold on every row, the last included.

use std::ops::{Add, Mul, Range};

use crate::reader::Reader;
use crate::Refusal;

const MAGIC: &[u8; 4] = b"ZKFS";
const VERSION: u8 = 2;
const WIDTH_I64: u8 = 0;
const BROADCAST: u8 = 0;

/// The longest trace taken, as a power of two: a statement of a few bytes can name any
/// length, and the verifier's work grows with it.
const MOST_VARS: usize = 20;

/// The deepest a program may nest. Proof systems walk its expressions by recursion, and a
/// stack that overflows aborts the process where nothing can catch it.
const MOST_DEPTH: usize = 1000;

/// One op of the constraint program, which is postfix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// Column `c` at the current row.
    Up(usize),
    /// Shift `j`: its column, `amount` rows on, and zero past the end of the trace.
    Down(usize),
    Const(i64),
    Add,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shift {
    pub column: usize,
    pub amount: usize,
}

/// A Word lookup: every cell of `column` lies in `[0, 2^width)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lookup {
    pub column: usize,
    pub width: u32,
}

/// A cell, as its column and its row.
pub type Cell = (usize, usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Selected {
    pub values: Vec<u64>,
    pub selections: Vec<Vec<Cell>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Permuted {
    pub pairs: Vec<(Vec<Cell>, Vec<Cell>)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tie {
    pub cell: Cell,
    pub target: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub value: usize,
    pub bits: Vec<usize>,
    pub result: usize,
}

/// A statement as the compiler writes it. Every index in it is in range.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub num_vars: usize,
    pub num_cols: usize,
    /// The public columns, which are the first ones.
    pub public: Vec<Vec<i64>>,
    pub shifts: Vec<Shift>,
    pub program: Program,
    pub lookups: Vec<Lookup>,
    pub selected: Vec<Selected>,
    pub permuted: Vec<Permuted>,
    pub ties: Vec<Tie>,
    pub reads: Vec<Read>,
}

impl Spec {
    /// Read a statement, holding every index to its range.
    pub fn read(bytes: &[u8]) -> Result<Spec, Refusal> {
        Spec::from(Reader::new(bytes))
    }

    pub(crate) fn from(mut r: Reader) -> Result<Spec, Refusal> {
        r.expect(MAGIC, "ZKFS")?;
        r.expect(&[VERSION], "version 2")?;
        let refusal = r.refuse("a trace of 2 to 2^20 rows");
        let num_vars = r.u32()? as usize;
        if !(1..=MOST_VARS).contains(&num_vars) {
            return Err(refusal);
        }
        let refusal = r.refuse("a trace of at least one column");
        let num_cols = r.u32()? as usize;
        if num_cols == 0 {
            return Err(refusal);
        }
        let num_public =
            r.index(num_cols.saturating_add(1), "no more public columns than columns")?;
        r.expect(&[WIDTH_I64], "the i64 cell width")?;
        let rows = 1usize << num_vars;

        let column = |r: &mut Reader| r.index(num_cols, "a column of the trace");
        let shifts = r.list(8, |r| {
            let column = column(r)?;
            let refusal = r.refuse("a shift by at least one row and less than the trace");
            let amount = r.u32()? as usize;
            (1..rows).contains(&amount).then_some(Shift { column, amount }).ok_or(refusal)
        })?;
        let refusal = r.refuse("a program of at least one constraint, nested at most 1000 deep");
        let ops = r.list(9, |r| {
            let refusal = r.refuse("an op and its argument");
            let (op, arg) = (r.u8()?, r.i64()?);
            let below = |limit: usize| usize::try_from(arg).ok().filter(|&index| index < limit);
            let op = match op {
                0 => below(num_cols).map(Op::Up),
                1 => below(shifts.len()).map(Op::Down),
                2 => Some(Op::Const(arg)),
                3 if arg == 0 => Some(Op::Add),
                4 if arg == 0 => Some(Op::Mul),
                _ => None,
            };
            op.ok_or(refusal)
        })?;
        let program = Program::new(ops).ok_or(refusal)?;
        let lookups = r.list(8, |r| {
            let column = column(r)?;
            let refusal = r.refuse("a Word width from 1 to 63");
            let width = r.u32()?;
            (1..64).contains(&width).then_some(Lookup { column, width }).ok_or(refusal)
        })?;
        let cells = |r: &mut Reader, columns: &[usize]| {
            r.list(8, |r| {
                let slot = r.index(columns.len(), "a slot of the group")?;
                Ok((columns[slot], r.index(rows, "a row of the trace")?))
            })
        };
        let selected = r.list(12, |r| {
            let columns = r.list(4, column)?;
            let values = r.list(8, Reader::u64)?;
            let selections = r.list(4, |r| {
                let refusal = r.refuse("a selection of as many cells as the group has values");
                let cells = cells(r, &columns)?;
                (cells.len() == values.len()).then_some(cells).ok_or(refusal)
            })?;
            Ok(Selected { values, selections })
        })?;
        let permuted = r.list(8, |r| {
            let columns = r.list(4, column)?;
            let pairs = r.list(8, |r| {
                let refusal = r.refuse("a pair of sides that hold as many cells each");
                let sides = (cells(r, &columns)?, cells(r, &columns)?);
                (sides.0.len() == sides.1.len()).then_some(sides).ok_or(refusal)
            })?;
            Ok(Permuted { pairs })
        })?;
        let ties = r.list(13, |r| {
            let cell = (column(r)?, r.index(rows, "a row of the trace")?);
            r.expect(&[BROADCAST], "a broadcast tie")?;
            Ok(Tie { cell, target: column(r)? })
        })?;
        let reads = r.list(12, |r| {
            let value = column(r)?;
            let refusal = r.refuse("one address bit per variable of the trace");
            let bits = r.list(4, column)?;
            if bits.len() != num_vars {
                return Err(refusal);
            }
            Ok(Read { value, bits, result: column(r)? })
        })?;

        // The public cells are uncounted: they are every byte left, and nothing is reserved
        // for them until those bytes are there.
        if num_public.checked_mul(rows * 8) != Some(r.rest().len()) {
            return Err(r.refuse("the public cells and nothing else"));
        }
        let public = r
            .rest()
            .chunks_exact(rows * 8)
            .map(|column| {
                column
                    .chunks_exact(8)
                    .map(|cell| i64::from_be_bytes(cell.try_into().unwrap()))
                    .collect()
            })
            .collect();
        Ok(Spec {
            num_vars,
            num_cols,
            public,
            shifts,
            program,
            lookups,
            selected,
            permuted,
            ties,
            reads,
        })
    }

    pub fn rows(&self) -> usize {
        1 << self.num_vars
    }

    /// The width of the largest range table worth its rows, which is what a wide range check
    /// is cut into: the trace's own length, within 8 to 16 bits.
    pub fn limb_bits(&self) -> u32 {
        (self.num_vars as u32).clamp(8, 16)
    }

    /// The column `op` reads, and how many rows on, if it reads one.
    pub fn source(&self, op: Op) -> Option<Shift> {
        match op {
            Op::Up(column) => Some(Shift { column, amount: 0 }),
            Op::Down(j) => Some(self.shifts[j]),
            _ => None,
        }
    }
}

/// A postfix program that leaves one value per root and never pops an empty stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    ops: Vec<Op>,
    /// Where the value that each op completes begins.
    starts: Vec<usize>,
    /// Where each root begins; it ends where the next one does.
    roots: Vec<usize>,
}

impl Program {
    fn new(ops: Vec<Op>) -> Option<Program> {
        // Where each value on the stack starts, and how deep it nests.
        let mut stack: Vec<(usize, usize)> = Vec::new();
        let mut starts = Vec::with_capacity(ops.len());
        for (at, op) in ops.iter().enumerate() {
            let (start, depth) = match op {
                Op::Add | Op::Mul => {
                    let (_, right) = stack.pop()?;
                    let (start, left) = stack.pop()?;
                    (start, 1 + left.max(right))
                }
                _ => (at, 0),
            };
            if depth > MOST_DEPTH {
                return None;
            }
            starts.push(start);
            stack.push((start, depth));
        }
        let roots: Vec<usize> = stack.into_iter().map(|(start, _)| start).collect();
        (!roots.is_empty()).then_some(Program { ops, starts, roots })
    }

    pub fn ops(&self) -> &[Op] {
        &self.ops
    }

    pub fn num_roots(&self) -> usize {
        self.roots.len()
    }

    /// The factors of root `k`: the root cut at every product it is made of, each factor a
    /// program of its own that is a cell, a constant or a sum.
    ///
    /// They are what must not wrap. A field has no zero divisors, so a product vanishes
    /// modulo `p` exactly when a factor does, as it does over the integers.
    pub fn factors(&self, k: usize) -> impl Iterator<Item = &[Op]> {
        let mut ends = vec![self.roots.get(k + 1).copied().unwrap_or(self.ops.len())];
        std::iter::from_fn(move || {
            let mut end = ends.pop()?;
            // A product's operands stand just before it, the right one last.
            while self.ops[end - 1] == Op::Mul {
                end -= 1;
                ends.push(self.starts[end - 1]);
            }
            Some(self.range(end))
        })
    }

    /// The ops of the value that ends before op `end`.
    fn range(&self, end: usize) -> &[Op] {
        let range: Range<usize> = self.starts[end - 1]..end;
        &self.ops[range]
    }
}

/// Run a program and return what it leaves on the stack, one value per root.
///
/// `E` is whatever the caller computes in: integers, intervals, field elements, or the
/// expressions of a proof system's constraint builder. `leaf` gives the value of every op
/// that is not an [`Op::Add`] or an [`Op::Mul`].
pub fn eval<E: Add<Output = E> + Mul<Output = E>>(
    ops: &[Op],
    mut leaf: impl FnMut(Op) -> E,
) -> Vec<E> {
    let mut stack: Vec<E> = Vec::new();
    for &op in ops {
        let value = match op {
            Op::Add | Op::Mul => {
                let (right, left) = (stack.pop(), stack.pop());
                let (left, right) = left.zip(right).expect("a program never pops an empty stack");
                if op == Op::Add {
                    left + right
                } else {
                    left * right
                }
            }
            _ => leaf(op),
        };
        stack.push(value);
    }
    stack
}
