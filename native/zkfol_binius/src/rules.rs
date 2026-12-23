//! The statement's rules as a circuit on words.
//!
//! Every number is a word of its own, and a column of zeros and ones takes 64 cells to a word.
//! All arithmetic is modulo `2^64`. The statement's bounds leave no factor of a root room to reach
//! that, so a factor is zero there exactly where it is zero over the integers. Of a root's factors
//! one has to be zero, and that is what is asked: their product can vanish without.
//!
//! A root whose factors are all flags is asked on 64 rows at once. For any other the prover says
//! which factor is zero. Cells that the statement gives are numbers of the circuit, so it is a
//! circuit for this statement and no other.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Add, Mul};

use binius_core::constraint_system::{Shift, ValueIndex};
use zkfol_field::layout::MOST_COLUMNS;
use zkfol_field::{eval, limited, Bound, Cell, Op, Refusal, Spec, Statement};

use crate::circuit::{plain, Bit, Circuit, Value};
use crate::network::permuted;

/// The most words a circuit has, the most constraints of a kind, and the most terms of all their
/// operands. Checking them takes memory and time in proportion.
const MOST_WORDS: usize = 1 << 19;
const MOST_CONSTRAINTS: usize = 1 << 19;
const MOST_TERMS: usize = 1 << 22;

/// The most ops of roots on rows: what the circuit takes to write, before it is checked.
const MOST_STEPS: usize = 1 << 22;

/// The most switches of all networks together.
const MOST_SWITCHES: usize = 1 << 16;

/// Where a column's cells are.
enum Column {
    /// In the statement.
    Given(Vec<u64>),
    /// In the bits of committed words, from this one on.
    Flags(u32),
    /// Each a committed word, from this one on, and the bits that can be set in it.
    Numbers(u32, u64),
}

/// A cell of a row: its column, whether that has zeros and ones alone, and how many rows on.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    column: usize,
    flag: bool,
    on: usize,
}

/// A number of a row: so many times each part, and a constant.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Sum {
    parts: BTreeMap<Part, u64>,
    constant: u64,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Cell(Place),
    Product(Box<[Sum; 2]>),
}

/// The exclusive-or of a few flags, or where it is `turned` the opposite.
struct Flag {
    places: Vec<Place>,
    turned: bool,
}

/// A factor of a root, which is zero where the flag is, or where the sum is.
enum Factor {
    Flag(Flag),
    Sum(Sum),
}

enum Root {
    /// One of these flags is zero.
    Flags(Vec<Flag>),
    /// One of these flags is one, and the others are zero.
    Single(Vec<Place>),
    /// One of these factors is zero.
    Factors(Vec<Factor>),
}

struct Rules<'a> {
    spec: &'a Spec,
    circuit: Circuit,
    columns: Vec<Column>,
}

/// The circuit of `statement`, with the words that a prover commits for `cells`, its whole trace.
/// A verifier has no cells and gets the same circuit.
pub fn circuit(statement: &Statement, cells: Option<&[Vec<i64>]>) -> Result<Circuit, Refusal> {
    let spec = &statement.spec;
    let switches = shaped(statement)?;
    let roots = roots(statement);
    counted(statement, &roots, switches)?;
    let mut rules = Rules { spec, circuit: Circuit::new(cells.is_some()), columns: Vec::new() };
    for (column, bound) in statement.bounds.iter().enumerate() {
        rules.column(column, *bound, cells.map(|cells| cells[column].as_slice()));
    }
    rules.roots(&roots)?;
    rules.ties()?;
    rules.multisets()?;
    rules.reads()?;
    Ok(rules.circuit)
}

/// The roots, as what makes each of them zero.
fn roots(statement: &Statement) -> Vec<Root> {
    let spec = &statement.spec;
    let flag = |(column, bound): (usize, &Bound)| match bound {
        Bound::Public => spec.public[column].iter().all(|&cell| cell < 2),
        bound => *bound == Bound::Bits(1),
    };
    let flags: Vec<bool> = statement.bounds.iter().enumerate().map(flag).collect();
    let leaf = |op| match (op, spec.source(op)) {
        (Op::Const(number), _) => Sum::from(number as u64),
        (_, Some(from)) => {
            let place = Place { column: from.column, flag: flags[from.column], on: from.amount };
            Sum { parts: [(Part::Cell(place), 1)].into(), constant: 0 }
        }
        _ => unreachable!("a leaf is a constant or reads a column"),
    };
    let program = &spec.program;
    let root = |root| {
        let factors = program.factors(root);
        Root::of(
            factors.map(|ops| eval(ops, &leaf).pop().expect("a factor is one value")).collect(),
        )
    };
    (0..program.num_roots()).map(root).collect()
}

/// Refuse a statement whose circuit would be too large by the shape of its trace, and answer
/// how many switches its networks take.
fn shaped(statement: &Statement) -> Result<usize, Refusal> {
    let spec = &statement.spec;
    let rows = spec.rows();
    limited("columns", spec.num_cols, MOST_COLUMNS)?;
    let column = |bound: &Bound| match bound {
        Bound::Bits(1) => rows.div_ceil(64),
        _ => rows,
    };
    limited("words", statement.bounds.iter().map(column).sum(), MOST_WORDS)?;
    let targets: BTreeSet<usize> = spec.ties.iter().map(|tie| tie.target).collect();
    limited("ties", spec.ties.len() + targets.len() * rows, MOST_CONSTRAINTS)?;
    let mut reads: BTreeMap<usize, usize> = BTreeMap::new();
    spec.reads.iter().for_each(|read| *reads.entry(read.value).or_default() += 1);
    let reads = reads.into_values().map(|count| rows * (1 + count));
    let selections = spec.selected.iter().flat_map(|group| &group.selections).map(Vec::len);
    let pairs = spec.permuted.iter().flat_map(|group| &group.pairs).map(|pair| pair.0.len());
    let switches: usize = selections.chain(pairs).chain(reads).map(switches).sum();
    limited("switches", switches, MOST_SWITCHES)?;
    Ok(switches)
}

/// Refuse a statement whose roots would make its circuit too large, before it is written.
fn counted(statement: &Statement, roots: &[Root], switches: usize) -> Result<(), Refusal> {
    let spec = &statement.spec;
    let rows = spec.rows();
    let program = &spec.program;
    let times = |root: &Root| match root {
        Root::Factors(_) => rows - 1,
        _ => rows.div_ceil(64),
    };
    let steps = roots.iter().enumerate().map(|(at, root)| {
        let ops: usize = program.factors(at).map(<[Op]>::len).sum();
        (ops + root.cost()) * times(root)
    });
    limited("steps of the roots", steps.sum(), MOST_STEPS)?;
    // The constraints there are at the least: a bound for every cell of a number, one for each
    // root and tie on each row, and one for each switch.
    let bounded = statement.bounds.iter().filter(|bound| matches!(bound, Bound::Bits(2..=63)));
    let targets: BTreeSet<usize> = spec.ties.iter().map(|tie| tie.target).collect();
    let least = bounded.count() * rows
        + roots.iter().map(times).sum::<usize>()
        + spec.ties.len()
        + targets.len() * rows
        + switches;
    limited("constraints", least, 2 * MOST_CONSTRAINTS)
}

/// The switches of a network for so many records, about: one for each on every layer.
fn switches(records: usize) -> usize {
    records.saturating_mul(records.next_power_of_two().ilog2() as usize)
}

impl Rules<'_> {
    /// Refuse a circuit that has grown too large.
    fn room(&self) -> Result<(), Refusal> {
        let (words, constraints, terms) = self.circuit.size();
        limited("words", words, MOST_WORDS)?;
        limited("constraints", constraints, MOST_CONSTRAINTS)?;
        limited("terms of constraints", terms, MOST_TERMS)
    }

    /// Commit a column, and hold its cells to their bound.
    fn column(&mut self, column: usize, bound: Bound, cells: Option<&[i64]>) {
        let (rows, first) = (self.spec.rows(), self.circuit.committed() as u32);
        let circuit = &mut self.circuit;
        let cell = |row: usize| cells.expect("a prover's cells")[row] as u64;
        self.columns.push(match bound {
            Bound::Public => {
                Column::Given(self.spec.public[column].iter().map(|&cell| cell as u64).collect())
            }
            Bound::Bits(1) => {
                for from in (0..rows).step_by(64) {
                    let rows = from..rows.min(from + 64);
                    let flags = |_: &Circuit| {
                        rows.clone().map(|row| (cell(row) & 1) << (row - from)).sum()
                    };
                    let word = circuit.commit(u64::MAX, flags);
                    // What is past the end of a short trace is read as zero.
                    if rows.len() < 64 {
                        let past = circuit.shifted(&word, Shift::srl(rows.len()));
                        circuit.zero(past);
                    }
                }
                Column::Flags(first)
            }
            Bound::Bits(bits) => {
                for row in 0..rows {
                    let word = circuit.commit(u64::MAX, |_| cell(row));
                    if bits < u64::BITS {
                        let above = circuit.shifted(&word, Shift::srl(bits as usize));
                        circuit.zero(above);
                    }
                }
                Column::Numbers(first, u64::MAX >> (64 - bits.min(64)))
            }
        });
    }

    /// A cell that both sides know: one that the statement gives, or one past the end.
    fn known(&self, place: Place, row: usize) -> Option<u64> {
        let at = row + place.on;
        match &self.columns[place.column] {
            _ if at >= self.spec.rows() => Some(0),
            Column::Given(cells) => Some(cells[at]),
            _ => None,
        }
    }

    /// The bit that a flag is, where the prover commits it.
    fn bit(&self, place: Place, row: usize) -> Bit {
        let at = row + place.on;
        let Column::Flags(first) = self.columns[place.column] else { unreachable!("a flag") };
        Bit { word: ValueIndex::private(first + at as u32 / 64), at: at % 64 }
    }

    fn cell(&mut self, place: Place, row: usize) -> Value {
        if let Some(number) = self.known(place, row) {
            return self.circuit.number(number);
        }
        match self.columns[place.column] {
            Column::Numbers(first, may) => {
                plain(ValueIndex::private(first + (row + place.on) as u32), may)
            }
            _ => self.bit(place, row).low(),
        }
    }

    /// The cell of a column on a row.
    fn at(&mut self, (column, row): Cell) -> Value {
        self.cell(Place { column, flag: false, on: 0 }, row)
    }
}

impl Rules<'_> {
    /// On every row but the last some factor of each root is zero.
    fn roots(&mut self, roots: &[Root]) -> Result<(), Refusal> {
        let last = self.spec.rows() - 1;
        for from in (0..last).step_by(64) {
            // The rows past those that a root is asked on, which are the highest bits.
            let past = 64 - (last - from).min(64);
            for root in roots {
                match root {
                    Root::Flags(flags) => self.flags(flags, from, past),
                    Root::Single(places) => self.single(places, from, past),
                    Root::Factors(_) => continue,
                }
                self.room()?;
            }
        }
        for row in 0..last {
            for root in roots {
                if let Root::Factors(factors) = root {
                    self.factors(factors, row);
                    self.room()?;
                }
            }
        }
        Ok(())
    }

    /// Ask that one of `flags` is zero, on 64 rows from `from` on but for the highest `past`.
    fn flags(&mut self, flags: &[Flag], from: usize, past: usize) {
        let mut flags = flags.iter();
        let first = flags.next().expect("a root has a factor");
        let mut all = self.lanes(first, from, past);
        while let Some(flag) = flags.next() {
            if all.is_zero() {
                return;
            }
            let lanes = self.lanes(flag, from, past);
            let last = flags.len() == 0;
            all = self.circuit.either(&all, &Value::default(), &lanes, last);
            if last {
                return;
            }
        }
        self.circuit.zero(all);
    }

    /// Ask that one of the flags in `places` is one and the others are zero, on as many rows.
    fn single(&mut self, places: &[Place], from: usize, past: usize) {
        let mut some = Value::default();
        for &place in places {
            let lanes = self.lanes(&Flag { places: vec![place], turned: false }, from, past);
            if !some.is_zero() && !lanes.is_zero() {
                self.circuit.either(&some, &Value::default(), &lanes, true);
            }
            some = self.circuit.short(some.xor(&lanes));
        }
        let every = self.circuit.number(u64::MAX << past);
        self.circuit.zero(some.xor(&every));
    }

    /// A flag on 64 rows, a bit to each, moved up so that the highest `past` of them are gone.
    fn lanes(&mut self, flag: &Flag, from: usize, past: usize) -> Value {
        let rows = self.spec.rows();
        let mut lanes = self.circuit.number(if flag.turned { u64::MAX } else { 0 });
        for place in &flag.places {
            let from = from + place.on;
            match &self.columns[place.column] {
                Column::Given(cells) => {
                    let cells = cells[from.min(rows)..].iter().take(64);
                    let word = cells.enumerate().map(|(k, cell)| cell << k).sum();
                    lanes.toggle(&self.circuit.number(word));
                }
                &Column::Flags(first) => {
                    // They can begin in one word and end in the next.
                    let at = from % 64;
                    let low = (from / 64, Some(Shift::srl(at)));
                    let high = (from / 64 + 1, (at > 0).then(|| Shift::sll(64 - at)));
                    for (word, shift) in [low, high] {
                        if let Some(shift) = shift.filter(|_| word < rows.div_ceil(64)) {
                            let word = plain(ValueIndex::private(first + word as u32), u64::MAX);
                            lanes.toggle(&self.circuit.shifted(&word, shift));
                        }
                    }
                }
                Column::Numbers(..) => unreachable!("a flag"),
            }
        }
        self.circuit.shifted(&lanes, Shift::sll(past))
    }

    /// Ask that one of `factors` is zero on `row`.
    fn factors(&mut self, factors: &[Factor], row: usize) {
        let (mut numbers, mut masks) = (Vec::new(), Vec::new());
        for factor in factors {
            let value = match factor {
                Factor::Flag(flag) => self.mask(flag, row),
                Factor::Sum(sum) => {
                    let [more, less] = self.sides(sum, row);
                    more.xor(&less)
                }
            };
            if value.is_zero() {
                return;
            }
            // A number that both sides know, and that is not zero, is no way out.
            match factor {
                _ if value.is_number() => {}
                Factor::Flag(_) => masks.push(value),
                Factor::Sum(_) => numbers.push(value),
            }
        }
        let mut left = numbers.len() + masks.len();
        let (mut numbers, mut masks) = (numbers.into_iter(), masks.into_iter());
        let first = numbers.next().or_else(|| masks.next());
        let mut zero = first.unwrap_or_else(|| self.circuit.number(1));
        if left < 2 {
            return self.circuit.zero(zero);
        }
        for number in numbers {
            left -= 1;
            // The prover says which of the two is zero.
            let keep = self.circuit.choice(|own| own.read(&zero) == 0);
            zero = self.circuit.either(&zero, &number, &keep, left == 1);
        }
        for mask in masks {
            left -= 1;
            zero = self.circuit.either(&zero, &Value::default(), &mask, left == 1);
        }
    }

    /// A flag on `row` in all 64 places.
    fn mask(&mut self, flag: &Flag, row: usize) -> Value {
        let every = self.circuit.number(u64::MAX);
        let mut mask = if flag.turned { every.clone() } else { Value::default() };
        for &place in &flag.places {
            match self.known(place, row) {
                Some(0) => {}
                Some(_) => mask.toggle(&every),
                None => mask.toggle(&self.bit(place, row).mask()),
            }
        }
        mask
    }

    /// Two words that are equal where `sum` is zero on `row`: what it adds, and what it takes away.
    fn sides(&mut self, sum: &Sum, row: usize) -> [Value; 2] {
        let mut constant = sum.constant;
        let mut sides = [Vec::new(), Vec::new()];
        for (part, &times) in &sum.parts {
            let value = match part {
                Part::Cell(place) => match self.known(*place, row) {
                    Some(cell) => {
                        constant = constant.wrapping_add(cell.wrapping_mul(times));
                        continue;
                    }
                    None => self.cell(*place, row),
                },
                Part::Product(factors) => self.product(factors, row),
            };
            for (taken, at) in digits(times) {
                sides[taken].push(self.circuit.shifted(&value, Shift::sll(at)));
            }
        }
        let (taken, constant) = signed(constant);
        sides[taken].push(self.circuit.number(constant));
        sides.map(|side| self.total(side))
    }

    /// The sum of `values` modulo `2^64`.
    fn total(&mut self, values: Vec<Value>) -> Value {
        let mut sums: Vec<Value> = Vec::new();
        // A number that can have no bit set is zero.
        for value in values.into_iter().filter(|value| !value.is_zero() && value.may != 0) {
            // Numbers that share no bit add up without a constraint.
            match sums.iter_mut().find(|sum| sum.may & value.may == 0) {
                Some(sum) => sum.toggle(&value),
                None => sums.push(value),
            }
        }
        let sum = sums.into_iter().reduce(|sum, value| self.circuit.sum(&sum, &value));
        sum.unwrap_or_default()
    }

    /// `sum` on `row` as one value.
    fn number(&mut self, sum: &Sum, row: usize) -> Value {
        let [more, less] = self.sides(sum, row);
        if less.is_zero() {
            return more;
        }
        let number = |own: &Circuit| own.read(&more).wrapping_sub(own.read(&less));
        let number = self.circuit.commit(u64::MAX, number);
        let back = self.circuit.sum(&number, &less);
        self.circuit.zero(back.xor(&more));
        number
    }

    fn product(&mut self, factors: &[Sum; 2], row: usize) -> Value {
        let none = Value::default();
        // A flag is a mask on the other factor.
        for (one, other) in [(0, 1), (1, 0)] {
            if let Some(flag) = factors[one].flag().filter(|_| factors[one].counts()) {
                let (mask, other) = (self.mask(&flag, row), self.number(&factors[other], row));
                return self.circuit.either(&other, &none, &mask, false);
            }
        }
        // And so is every bit of a number, on the other as far up.
        let [mut long, mut short] = [&factors[0], &factors[1]].map(|sum| self.number(sum, row));
        if long.may.count_ones() < short.may.count_ones() {
            std::mem::swap(&mut long, &mut short);
        }
        if short.may == 0 {
            return none;
        }
        // Each bit's constraint reads the long one, which is one word for that.
        let long = self.circuit.named(&long).1;
        let (word, short) = self.circuit.named(&short);
        let mut parts = Vec::new();
        for at in (0..64).filter(|at| short.may >> at & 1 == 1) {
            let part = self.circuit.shifted(&long, Shift::sll(at));
            parts.push(self.circuit.either(&part, &none, &Bit { word, at }.mask(), false));
        }
        self.total(parts)
    }
}

impl Rules<'_> {
    /// A tied cell is the one number that its target holds.
    fn ties(&mut self) -> Result<(), Refusal> {
        let spec = self.spec;
        for tie in &spec.ties {
            let own = self.at(tie.cell).xor(&self.at((tie.target, 0)));
            self.circuit.zero(own);
        }
        let targets: BTreeSet<usize> = spec.ties.iter().map(|tie| tie.target).collect();
        for target in targets {
            for row in 1..spec.rows() {
                let moved = self.at((target, row - 1)).xor(&self.at((target, row)));
                self.circuit.zero(moved);
            }
        }
        self.room()
    }

    /// The two sides of every multiset claim are the same numbers in some order.
    fn multisets(&mut self) -> Result<(), Refusal> {
        let spec = self.spec;
        for group in &spec.selected {
            for selection in &group.selections {
                let values = group.values.iter().map(|&value| self.circuit.number(value));
                let values = values.collect();
                self.multiset(selection, values);
                self.room()?;
            }
        }
        for (one, other) in spec.permuted.iter().flat_map(|group| &group.pairs) {
            let values = other.iter().map(|&cell| self.at(cell)).collect();
            self.multiset(one, values);
            self.room()?;
        }
        Ok(())
    }

    fn multiset(&mut self, cells: &[Cell], values: Vec<Value>) {
        let cells: Vec<Value> = cells.iter().map(|&cell| self.at(cell)).collect();
        let [from, to] = [&cells, &values].map(|side| self.sorted(side));
        let mut order = vec![0; cells.len()];
        from.into_iter().zip(to).for_each(|(from, to)| order[to] = from);
        let cells = cells.into_iter().map(|cell| vec![cell]).collect();
        for (cell, value) in permuted(&mut self.circuit, cells, &order).into_iter().zip(&values) {
            self.circuit.zero(cell[0].xor(value));
        }
    }

    /// Where the numbers are that a prover has for `values`, the least first.
    fn sorted(&self, values: &[Value]) -> Vec<usize> {
        let mut order: Vec<usize> = (0..values.len()).collect();
        if self.circuit.proves() {
            order.sort_by_cached_key(|&at| self.circuit.read(&values[at]));
        }
        order
    }

    /// A computed read finds the cell at its address. The cells of a column and all that is read
    /// from it are put in the order of their addresses. Then no address is passed over, and what
    /// stands side by side at one address is the same number.
    fn reads(&mut self) -> Result<(), Refusal> {
        let spec = self.spec;
        let rows = spec.rows();
        // An address is the highest bits of a word.
        let below = 64 - spec.num_vars;
        let values: BTreeSet<usize> = spec.reads.iter().map(|read| read.value).collect();
        for value in values {
            let mut records = Vec::new();
            for row in 0..rows {
                records.push([self.circuit.number((row as u64) << below), self.at((value, row))]);
            }
            for read in spec.reads.iter().filter(|read| read.value == value) {
                for row in 0..rows {
                    let mut address = Value::default();
                    for (k, &column) in read.bits.iter().enumerate() {
                        let place = Place { column, flag: true, on: 0 };
                        let bit = match self.known(place, row) {
                            Some(bit) => self.circuit.number(bit << (below + k)),
                            None => {
                                let low = self.bit(place, row).low();
                                self.circuit.shifted(&low, Shift::sll(below + k))
                            }
                        };
                        address.toggle(&bit);
                    }
                    records.push([address, self.at((read.result, row))]);
                }
            }
            let addresses: Vec<Value> =
                records.iter().map(|[address, _]| address.clone()).collect();
            let order = self.sorted(&addresses);
            // A number that leaves room for an address shares its word.
            let may = records.iter().fold(0, |may, [_, number]| may | number.may);
            let records = records.into_iter().map(|[address, number]| match may >> below {
                0 => vec![address.xor(&number)],
                _ => vec![address, number],
            });
            let records = permuted(&mut self.circuit, records.collect(), &order);
            let records: Vec<Vec<Value>> = records
                .into_iter()
                .map(|record| record.iter().map(|word| self.circuit.named(word).1).collect())
                .collect();
            for pair in records.windows(2) {
                self.neighbours(&pair[0], &pair[1], below);
            }
            self.room()?;
        }
        Ok(())
    }

    /// Ask that `two` is `one` again, or has the next address after it.
    fn neighbours(&mut self, one: &[Value], two: &[Value], below: usize) {
        let addresses =
            [one, two].map(|record| self.circuit.shifted(&record[0], Shift::srl(below)));
        let next = self.circuit.number(1);
        let next = self.circuit.sum(&addresses[0], &next).xor(&addresses[1]);
        let again = self
            .circuit
            .choice(|own| one.iter().zip(two).all(|(one, two)| own.read(one) == own.read(two)));
        for (at, (one, two)) in one.iter().zip(two).enumerate() {
            let otherwise = if at == 0 { next.clone() } else { Value::default() };
            self.circuit.either(&one.xor(two), &otherwise, &again, true);
        }
    }
}

impl Root {
    fn of(factors: Vec<Sum>) -> Root {
        if let [sum] = &factors[..] {
            if let Some(places) = sum.single() {
                return Root::Single(places);
            }
        }
        if factors.iter().all(|sum| sum.flag().is_some()) {
            return Root::Flags(factors.iter().filter_map(Sum::flag).collect());
        }
        let factor = |sum: Sum| sum.flag().map_or_else(|| Factor::Sum(sum), Factor::Flag);
        Root::Factors(factors.into_iter().map(factor).collect())
    }
}

impl Root {
    /// The constraints that the products within its factors take on a row, at the most.
    fn cost(&self) -> usize {
        let Root::Factors(factors) = self else { return 0 };
        let sum = |factor: &Factor| match factor {
            Factor::Sum(sum) => sum.cost(),
            Factor::Flag(_) => 0,
        };
        factors.iter().map(sum).sum()
    }
}

impl From<u64> for Sum {
    fn from(constant: u64) -> Sum {
        Sum { parts: BTreeMap::new(), constant }
    }
}

impl Sum {
    /// The flags of a sum of nothing else, and how often each counts.
    fn places(&self) -> Option<Vec<(Place, u64)>> {
        let place = |(part, &times): (&Part, &u64)| match part {
            Part::Cell(place) if place.flag => Some((*place, times)),
            _ => None,
        };
        self.parts.iter().map(place).collect()
    }

    /// The flag that is zero where this sum is, if one or two make it up.
    fn flag(&self) -> Option<Flag> {
        let (places, turned) = match (&self.places()?[..], self.constant) {
            (&[(one, _)], 0) => (vec![one], false),
            (&[(one, times)], constant) if times.wrapping_add(constant) == 0 => (vec![one], true),
            (&[(one, p), (other, q)], 0) if p.wrapping_add(q) == 0 => (vec![one, other], false),
            (&[(one, p), (other, q)], constant) if p == q && p.wrapping_add(constant) == 0 => {
                (vec![one, other], true)
            }
            _ => return None,
        };
        Some(Flag { places, turned })
    }

    /// Whether this sum is one wherever its flag is.
    fn counts(&self) -> bool {
        matches!(
            (self.places().as_deref(), self.constant),
            (Some([(_, 1)]), 0) | (Some([(_, u64::MAX)]), 1)
        )
    }

    /// The flags of which one is one where this sum is zero, if that is what it says.
    fn single(&self) -> Option<Vec<Place>> {
        let places = self.places().filter(|places| places.len() > 2)?;
        let one = matches!(self.constant, 1 | u64::MAX);
        let own = places.iter().all(|&(_, times)| times.wrapping_add(self.constant) == 0);
        (one && own).then(|| places.into_iter().map(|(place, _)| place).collect())
    }

    /// The constraints that its products take on a row, at the most: one where a flag masks
    /// the other factor, and otherwise two for each bit of the shorter number.
    fn cost(&self) -> usize {
        let part = |part: &Part| match part {
            Part::Cell(_) => 0,
            Part::Product(factors) => {
                let [one, other] = &**factors;
                let own = if one.counts() || other.counts() { 1 } else { 128 };
                own + one.cost() + other.cost()
            }
        };
        self.parts.keys().map(part).sum()
    }

    fn times(mut self, times: u64) -> Sum {
        self.constant = self.constant.wrapping_mul(times);
        self.parts.values_mut().for_each(|own| *own = own.wrapping_mul(times));
        self.parts.retain(|_, own| *own != 0);
        self
    }
}

impl Add for Sum {
    type Output = Sum;

    fn add(self, other: Sum) -> Sum {
        let (mut sum, less) =
            if self.parts.len() < other.parts.len() { (other, self) } else { (self, other) };
        sum.constant = sum.constant.wrapping_add(less.constant);
        for (part, times) in less.parts {
            let own = sum.parts.entry(part.clone()).or_default();
            *own = own.wrapping_add(times);
            if *own == 0 {
                sum.parts.remove(&part);
            }
        }
        sum
    }
}

impl Mul for Sum {
    type Output = Sum;

    fn mul(self, other: Sum) -> Sum {
        if self.parts.is_empty() {
            return other.times(self.constant);
        }
        if other.parts.is_empty() {
            return self.times(other.constant);
        }
        // A flag times itself is itself.
        if self == other && self.counts() {
            return self;
        }
        Sum { parts: [(Part::Product(Box::new([self, other])), 1)].into(), constant: 0 }
    }
}

/// A number modulo `2^64` as its size, after a one where it is below zero.
fn signed(number: u64) -> (usize, u64) {
    match (number as i64) < 0 {
        true => (1, number.wrapping_neg()),
        false => (0, number),
    }
}

/// A number modulo `2^64` as powers of two to add, or after a one to take away, no two of them
/// next to each other.
fn digits(number: u64) -> Vec<(usize, usize)> {
    let mut left = i128::from(number as i64);
    let mut digits = Vec::new();
    for at in 0.. {
        if left == 0 {
            break;
        }
        if left & 1 == 1 {
            let taken = left & 2 != 0;
            digits.push((usize::from(taken), at));
            left += if taken { 1 } else { -1 };
        }
        left >>= 1;
    }
    digits
}
