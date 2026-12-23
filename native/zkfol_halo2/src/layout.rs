//! How a statement is laid out on one halo2 circuit, and how many rows that takes.

use std::collections::BTreeSet;
use std::sync::Arc;

use zkfol_field::{limited, Bound, Cell, Refusal, Spec, Statement};

use crate::circuit::Rules;

/// The most rows of a circuit, as a power of two. Its parameters take a hash to the curve and
/// some curve arithmetic for each, two seconds for so many.
pub const MOST_DOUBLINGS: u32 = 14;

/// The most columns of a circuit: the trace's, and those that the rules add.
const MOST_COLUMNS: usize = 1 << 14;

/// The most cells that a constraint may multiply. The quotient of the constraints comes in as
/// many pieces, and putting them together takes a verifier work in their square.
const MOST_DEGREE: usize = 1 << 12;

/// The most shifts that may read one column. Opening it at so many places takes a verifier work
/// in their square.
const MOST_PLACES: usize = 1 << 10;

/// The longest trace that a computed index may read from. Every row of it takes a column.
const MOST_READ: usize = 1 << 8;

/// The most products in all the reads, each of them a sum over the trace.
const MOST_SUMMED: usize = 1 << 14;

/// The most values in one multiset claim. Each takes two columns.
const MOST_HELD: usize = 1 << 6;

/// The most cells that the key is made of. They are in the columns that say where a rule
/// holds, and in those with a cell in a multiset claim, and the verifier commits to them all.
const MOST_KEYED: usize = 1 << 19;

/// The most cells that a prover holds at once, in a hundred bytes or so each. The constraints
/// are divided on a domain longer than the circuit by as much as their degree.
const MOST_DIVIDED: usize = 1 << 25;

/// What a multiset claim holds on one of its rows.
#[derive(Clone, Copy, Debug)]
pub enum Held {
    Cell(Cell),
    Value(u64),
}

#[derive(Debug)]
pub struct Layout {
    pub spec: Spec,
    /// Rows of the circuit, as a power of two.
    pub doublings: u32,
    /// Rows past the trace that a shift can read.
    pub tail: usize,
    /// Bits of the widest range table.
    pub limb: u32,
    /// Columns of zeros and ones.
    pub booleans: Vec<usize>,
    /// Every other column with a bound to check, and its bits.
    pub ranges: Vec<(usize, u32)>,
    /// Rows that a constraint names by their number.
    pub marked: BTreeSet<usize>,
    /// Columns that a computed index reads from.
    pub read: BTreeSet<usize>,
    /// Each multiset claim: two sides that hold the same values.
    pub claims: Vec<[Vec<Held>; 2]>,
    /// Columns with a cell in a claim, and the most values that a side of one holds.
    pub claimed: BTreeSet<usize>,
    pub held: usize,
}

impl Layout {
    pub fn new(statement: &Statement) -> Result<Arc<Layout>, Refusal> {
        let spec = statement.spec.clone();
        let rows = spec.rows();
        // The circuit has more rows than the trace, but these are known at once.
        limited("rows", rows, 1 << MOST_DOUBLINGS)?;
        let mut places = vec![0; spec.num_cols];
        spec.shifts.iter().for_each(|shift| places[shift.column] += 1);
        limited("shifts of one column", places.into_iter().fold(0, usize::max), MOST_PLACES)?;
        if !spec.reads.is_empty() {
            limited("rows to read from at a computed index", rows, MOST_READ)?;
            limited("products in computed reads", rows * spec.reads.len(), MOST_SUMMED)?;
        }

        let cells = |cells: &Vec<Cell>| cells.iter().copied().map(Held::Cell).collect();
        let selected = spec.selected.iter().flat_map(|group| {
            let values: Vec<Held> = group.values.iter().copied().map(Held::Value).collect();
            group.selections.iter().map(move |selection| [cells(selection), values.clone()])
        });
        let pairs = spec.permuted.iter().flat_map(|group| &group.pairs);
        let claims: Vec<[Vec<Held>; 2]> =
            selected.chain(pairs.map(|(one, other)| [cells(one), cells(other)])).collect();
        let held = claims.iter().flatten().map(Vec::len).max().unwrap_or(0);
        limited("values in one multiset", held, MOST_HELD)?;
        let claimed = claims.iter().flatten().flatten().filter_map(|held| match *held {
            Held::Cell((column, _)) => Some(column),
            Held::Value(_) => None,
        });

        let bits = statement.options.field.bits();
        let checked =
            statement.bounds.iter().enumerate().filter_map(|(column, bound)| match *bound {
                Bound::Bits(own) if own < bits => Some((column, own)),
                // The verifier has the cells, or any element of the field will do.
                _ => None,
            });
        let (booleans, ranges): (Vec<_>, Vec<_>) = checked.partition(|&(_, bits)| bits == 1);
        let addressed = if spec.reads.is_empty() { 0..0 } else { 0..rows };
        let mut layout = Layout {
            doublings: 1,
            tail: spec.shifts.iter().map(|shift| shift.amount).max().unwrap_or(0),
            limb: 8,
            booleans: booleans.into_iter().map(|(column, _)| column).collect(),
            ranges,
            marked: spec.ties.iter().map(|tie| tie.cell.1).chain(addressed).collect(),
            read: spec.reads.iter().map(|read| read.value).collect(),
            claimed: claimed.collect(),
            claims,
            held,
            spec,
        };
        // halo2 looks a query up among all the others, so what there is of them is limited
        // before it is asked for its constraints. A shift reads a column at a place of its own.
        limited("columns", layout.columns() + layout.spec.shifts.len(), MOST_COLUMNS)?;

        // Some of the last rows blind the columns, and how many depends on the constraints.
        let probe = Arc::new(layout);
        let system = Rules::configured(&probe);
        layout = Arc::into_inner(probe).expect("nothing else keeps a layout");
        limited("cells in one product", system.degree(), MOST_DEGREE)?;
        let blind = system.blinding_factors() + 1;
        let claimed = layout.claims.iter().flatten().map(Vec::len).sum();
        let least = (rows + layout.tail).max(claimed) + blind;
        let mut doublings = least.max(system.minimum_rows()).next_power_of_two().ilog2();
        // The widest table that the rows needed anyway have room for, or else more rows. halo2
        // fills a table up to its last row, and wants one to do it on.
        loop {
            let room = (1usize << doublings) - blind;
            let fits = |limb: &u32| {
                layout.widths(*limb).iter().map(|bits| 1 << bits).sum::<usize>() < room
            };
            if let Some(limb) = (8..=16).rev().find(fits) {
                layout.limb = limb;
                break;
            }
            doublings += 1;
        }
        limited("rows of a circuit", 1 << doublings, 1 << MOST_DOUBLINGS)?;
        layout.doublings = doublings;
        let keyed = layout.fixed() + layout.claimed.len() + 1;
        limited("cells in the key", keyed << doublings, MOST_KEYED)?;
        // A lookup has three columns more: its two sides in order, and their running product.
        let divided = layout.columns() + layout.claimed.len() + 3 * layout.lookups();
        let domain = (system.degree() - 1).next_power_of_two() << doublings;
        limited("cells to divide its constraints on", divided * domain, MOST_DIVIDED)?;
        Ok(Arc::new(layout))
    }

    /// The columns that say where a rule holds: eleven for the roots, the ranges and the claims,
    /// and one for each row that a constraint names.
    fn fixed(&self) -> usize {
        11 + self.marked.len()
    }

    /// The lookups that hold cells to their bounds, one for each limb.
    fn lookups(&self) -> usize {
        self.ranges.iter().map(|&(_, bits)| bits.div_ceil(self.limb) as usize).sum()
    }

    /// Every column of the circuit.
    fn columns(&self) -> usize {
        let limbs = self.lookups() - self.ranges.len();
        let read = self.read.len() * self.spec.rows();
        self.spec.num_cols + self.fixed() + limbs + read + 2 * self.held
    }

    /// The widths of the range tables, where the widest is `limb`.
    pub fn widths(&self, limb: u32) -> BTreeSet<u32> {
        let cut = |&(_, bits): &(usize, u32)| {
            (0..bits).step_by(limb as usize).map(move |shift| (bits - shift).min(limb))
        };
        self.ranges.iter().flat_map(cut).collect()
    }
}
