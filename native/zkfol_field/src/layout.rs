//! How a statement is laid out on one trace, for a proof system with constraints on its rows
//! and lookups between them.
//!
//! The committed columns are the trace's own, public ones included, and then what the
//! layout adds: a copy per long shift, the limbs of wide range checks, and a count per
//! lookup table. The periodic columns are the ones neither side commits to, because both
//! compute them from the statement: row numbers, selectors, tables, public cells.
//!
//! Every lookup stays inside this one AIR, so an honest proof's lookup terminal is zero
//! whatever the witness is.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use crate::{limited, Bound, Cell, Refusal, Spec, Statement};

/// The most columns committed. A Boolean one takes a byte to state and half a kilobyte to
/// check.
pub const MOST_COLUMNS: usize = 1 << 14;

/// The most periodic cells computed, 128 MiB of them at eight bytes a cell and as much again
/// to work on. A statement asks for a whole column of them with a few bytes.
const MOST_PERIODIC: usize = 1 << 24;

/// The most lookup messages a row sends. Packing them takes time in their square, and their
/// sum is an expression that nests as deep as there are of them.
const MOST_MESSAGES: usize = 1 << 12;

/// A column both sides compute from the statement.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Periodic {
    /// The number of the row.
    Row,
    /// `[0, 2^bits)`, over and over.
    Table(u32),
    /// One on these rows, zero on the others.
    Rows(Range<usize>),
    /// A public column of the trace.
    Public(usize),
    /// These values at these rows, zero on the others.
    Cells(Vec<(usize, u64)>),
}

impl Periodic {
    pub fn period(&self, height: usize) -> usize {
        match self {
            Periodic::Table(bits) => 1 << bits,
            _ => height,
        }
    }

    /// The cells over one period, each number as the `element` it is.
    pub fn column<E: Clone>(
        &self,
        spec: &Spec,
        height: usize,
        element: impl Fn(i128) -> E,
    ) -> Vec<E> {
        match self {
            Periodic::Row | Periodic::Table(_) => {
                (0..self.period(height)).map(|i| element(i as i128)).collect()
            }
            Periodic::Rows(rows) => {
                (0..height).map(|i| element(rows.contains(&i).into())).collect()
            }
            Periodic::Public(column) => {
                padded(&spec.public[*column], height).map(|cell| element(cell.into())).collect()
            }
            Periodic::Cells(cells) => {
                let mut column = vec![element(0); height];
                cells.iter().for_each(|&(row, value)| column[row] = element(value.into()));
                column
            }
        }
    }
}

/// A trace column at the committed height. The rows added repeat the first, which keeps
/// every rule that looks at one row at a time.
pub fn padded(cells: &[i64], height: usize) -> impl Iterator<Item = i64> + '_ {
    (0..height).map(|i| cells.get(i).copied().unwrap_or(cells[0]))
}

/// Where a shift reads.
#[derive(Clone, Copy, Debug)]
pub enum Down {
    /// By one row: the column itself, on the next row. No root holds on the last row, so
    /// what stands past the end is never read.
    Next(usize),
    /// Further: a committed copy.
    Copy(usize),
}

/// A committed copy of `source`, `amount` rows on, and zero past the end of the trace.
#[derive(Debug)]
pub struct Copy {
    pub column: usize,
    pub source: usize,
    pub amount: usize,
    /// Periodic: the number of the row.
    pub row: usize,
    /// Periodic: the rows whose copy is a cell of the source, and the cells they copy.
    pub reads: usize,
    pub cells: usize,
}

/// What a range table is asked for on every row: a column less its upper limbs.
#[derive(Debug)]
pub struct Query {
    pub column: usize,
    /// Limb columns and the bits each is shifted by.
    pub limbs: Vec<(usize, u32)>,
}

/// The range table `[0, 2^bits)`.
#[derive(Debug)]
pub struct Table {
    pub bits: u32,
    /// Periodic: the entries.
    pub entries: usize,
    /// Committed: how often each entry is asked for.
    pub counts: usize,
    pub queries: Vec<Query>,
}

/// Every composed read of one column.
#[derive(Debug)]
pub struct Memory {
    pub value: usize,
    /// Periodic: the number of the row.
    pub row: usize,
    /// Committed: how often each row is read.
    pub counts: usize,
    /// The address bits, low first, and the result.
    pub reads: Vec<(Vec<usize>, usize)>,
}

/// What a multiset message carries besides its claim.
#[derive(Clone, Copy, Debug)]
pub enum Held {
    /// A cell of this committed column.
    Cell(usize),
    /// A value the statement gives, in this periodic column.
    Value(usize),
}

/// One side's messages of a multiset equality: on the rows `flag` marks, that claim
/// `claim` holds `held`. The two sides of every claim are the same multiset.
#[derive(Debug)]
pub struct Messages {
    pub sent: bool,
    pub flag: usize,
    pub claim: usize,
    pub held: Held,
}

#[derive(Debug)]
pub struct Layout {
    /// Committed rows: the trace's, or more where a table or privacy needs them.
    pub height: usize,
    /// Committed columns.
    pub width: usize,
    pub periodic: Vec<Periodic>,
    /// Periodic: the rows the roots hold on, when that is not every row but the last.
    pub gate: Option<usize>,
    /// Where each shift of the statement reads.
    pub downs: Vec<Down>,
    pub copies: Vec<Copy>,
    /// Columns of zeros and ones.
    pub booleans: Vec<usize>,
    pub tables: Vec<Table>,
    pub memories: Vec<Memory>,
    /// One per Selected group and per Permuted group.
    pub multisets: Vec<Vec<Messages>>,
    /// A tied cell's column, the periodic column that marks its row, and its target.
    pub ties: Vec<(usize, usize, usize)>,
    /// Columns that hold one value.
    pub constants: Vec<usize>,
    /// Periodic: the cells of each public column.
    pub public: Vec<usize>,
}

impl Layout {
    /// Lay out `statement` on at least `least` rows, or refuse one that asks for too much.
    pub fn new(statement: &Statement, least: usize) -> Result<Layout, Refusal> {
        let spec = &statement.spec;
        // A column of one byte in the statement is several in the layout.
        limited("columns", spec.num_cols, MOST_COLUMNS)?;
        let rows = spec.rows();
        let mut columns =
            Columns { width: spec.num_cols, periodic: Vec::new(), known: HashMap::new() };
        let mut copied = HashMap::new();
        let mut copies = Vec::new();
        let downs = spec
            .shifts
            .iter()
            .map(|shift| match shift.amount {
                1 => Down::Next(shift.column),
                amount => {
                    Down::Copy(*copied.entry((shift.column, amount)).or_insert_with(|| {
                        let column = columns.commit();
                        let row = columns.periodic(Periodic::Row);
                        let reads = columns.periodic(Periodic::Rows(0..rows - amount));
                        let cells = columns.periodic(Periodic::Rows(amount..rows));
                        let source = shift.column;
                        copies.push(Copy { column, source, amount, row, reads, cells });
                        column
                    }))
                }
            })
            .collect();

        let mut booleans = Vec::new();
        let mut asked: BTreeMap<u32, Vec<Query>> = BTreeMap::new();
        let checked = |(column, bound): (usize, &Bound)| match *bound {
            Bound::Bits(bits) if bits < statement.options.field.bits() => Some((column, bits)),
            // The verifier has the cells, or any element of the field will do.
            _ => None,
        };
        for (column, bits) in statement.bounds.iter().enumerate().filter_map(checked) {
            let table = spec.limb_bits();
            let shifts = (table..bits).step_by(table as usize);
            let limbs: Vec<(usize, u32)> =
                shifts.map(|shift| (columns.commit(), shift)).collect();
            let above = limbs.iter().map(|&(limb, shift)| (limb, Vec::new(), bits - shift));
            for (column, limbs, bits) in above.chain([(column, limbs.clone(), bits)]) {
                match bits.min(table) {
                    1 => booleans.push(column),
                    bits => asked.entry(bits).or_default().push(Query { column, limbs }),
                }
            }
        }
        let height = asked.keys().map(|bits| 1 << bits).fold(rows.max(least), usize::max);
        let tables = asked
            .into_iter()
            .map(|(bits, queries)| {
                let entries = columns.periodic(Periodic::Table(bits));
                Table { bits, entries, counts: columns.commit(), queries }
            })
            .collect();

        let mut reads: BTreeMap<usize, Vec<(Vec<usize>, usize)>> = BTreeMap::new();
        for read in &spec.reads {
            reads.entry(read.value).or_default().push((read.bits.clone(), read.result));
        }
        let memories = reads
            .into_iter()
            .map(|(value, reads)| {
                let row = columns.periodic(Periodic::Row);
                Memory { value, row, counts: columns.commit(), reads }
            })
            .collect();

        let selected = spec.selected.iter().map(|group| {
            let claims = group.selections.iter().map(Vec::as_slice).enumerate();
            let mut messages = columns.claimed(true, claims);
            let values: Vec<(u64, u64)> = (0..group.selections.len() as u64)
                .flat_map(|claim| group.values.iter().map(move |&value| (claim, value)))
                .collect();
            for values in values.chunks(height) {
                let cells = |of: fn(&(u64, u64)) -> u64| {
                    Periodic::Cells(values.iter().map(of).enumerate().collect())
                };
                messages.push(Messages {
                    sent: false,
                    flag: columns.periodic(Periodic::Rows(0..values.len())),
                    claim: columns.periodic(cells(|value| value.0)),
                    held: Held::Value(columns.periodic(cells(|value| value.1))),
                });
            }
            messages
        });
        let mut multisets: Vec<Vec<Messages>> = selected.collect();
        multisets.extend(spec.permuted.iter().map(|group| {
            let (ones, others) =
                (group.pairs.iter().map(|p| &p.0), group.pairs.iter().map(|p| &p.1));
            let mut messages = columns.claimed(true, ones.map(Vec::as_slice).enumerate());
            messages.extend(columns.claimed(false, others.map(Vec::as_slice).enumerate()));
            messages
        }));

        let ties = spec
            .ties
            .iter()
            .map(|tie| {
                let (column, row) = tie.cell;
                (column, columns.periodic(Periodic::Rows(row..row + 1)), tie.target)
            })
            .collect();
        let mut constants: Vec<usize> = spec.ties.iter().map(|tie| tie.target).collect();
        constants.sort_unstable();
        constants.dedup();
        let public =
            (0..spec.public.len()).map(|c| columns.periodic(Periodic::Public(c))).collect();
        let gate = (height > rows).then(|| columns.periodic(Periodic::Rows(0..rows - 1)));

        let Columns { width, periodic, .. } = columns;
        limited("columns", width, MOST_COLUMNS)?;
        limited("periodic cells", periodic.len() * height, MOST_PERIODIC)?;
        let layout = Layout {
            height,
            width,
            periodic,
            gate,
            downs,
            copies,
            booleans,
            tables,
            memories,
            multisets,
            ties,
            constants,
            public,
        };
        limited("lookup messages", layout.messages(), MOST_MESSAGES)?;
        Ok(layout)
    }

    /// The columns read on the next row as well as on their own.
    pub fn nexts(&self) -> BTreeSet<usize> {
        let shifted = self.downs.iter().filter_map(|down| match *down {
            Down::Next(column) => Some(column),
            Down::Copy(_) => None,
        });
        shifted.chain(self.constants.iter().copied()).collect()
    }

    /// How many lookup messages a row sends.
    pub fn messages(&self) -> usize {
        let tables = self.tables.iter().map(|table| table.queries.len() + 1);
        let memories = self.memories.iter().map(|memory| memory.reads.len() + 1);
        let multisets = self.multisets.iter().map(Vec::len);
        2 * self.copies.len() + tables.chain(memories).chain(multisets).sum::<usize>()
    }
}

/// The columns handed out so far.
struct Columns {
    width: usize,
    periodic: Vec<Periodic>,
    known: HashMap<Periodic, usize>,
}

impl Columns {
    fn commit(&mut self) -> usize {
        self.width += 1;
        self.width - 1
    }

    fn periodic(&mut self, column: Periodic) -> usize {
        *self.known.entry(column).or_insert_with_key(|column| {
            self.periodic.push(column.clone());
            self.periodic.len() - 1
        })
    }

    /// The messages that name the cells of every claim. A cell that several claims name, or
    /// one names twice, is sent once for each time.
    fn claimed<'a>(
        &mut self,
        sent: bool,
        claims: impl Iterator<Item = (usize, &'a [Cell])>,
    ) -> Vec<Messages> {
        let mut named: HashMap<Cell, usize> = HashMap::new();
        let mut layers: BTreeMap<(usize, usize), Vec<(usize, u64)>> = BTreeMap::new();
        for (claim, cells) in claims {
            for &(column, row) in cells {
                let times = named.entry((column, row)).or_default();
                layers.entry((column, *times)).or_default().push((row, claim as u64));
                *times += 1;
            }
        }
        layers
            .into_iter()
            .map(|((column, _), rows)| Messages {
                sent,
                flag: self
                    .periodic(Periodic::Cells(rows.iter().map(|&(row, _)| (row, 1)).collect())),
                claim: self.periodic(Periodic::Cells(rows)),
                held: Held::Cell(column),
            })
            .collect()
    }
}
