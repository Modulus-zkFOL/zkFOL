//! The statement's rules as a Stwo component.
//!
//! Stwo takes constraints of degree three and no higher, on every row of a trace that wraps
//! around. So the rules are written down first. A periodic column says where a rule that
//! spares the last row holds, and a product of too many cells is cut by committing a factor.

use std::collections::BTreeSet;

use stwo::core::fields::m31::{BaseField, P};
use stwo_constraint_framework::preprocessed_columns::PreProcessedColumnId;
use stwo_constraint_framework::{
    relation, EvalAtRow, FrameworkEval, RelationEntry, ORIGINAL_TRACE_IDX,
};
use zkfol_field::layout::Layout;
use zkfol_field::rules::{state, Bus, Row, Times};
use zkfol_field::Spec;

// A message is the number of its bus and up to two values.
relation!(Messages, 3);

/// The highest degree a constraint may have.
const MOST_DEGREE: usize = 3;

/// A value at one row, before there is a row.
#[derive(Clone, Debug)]
pub enum Expr {
    Cell(usize),
    Next(usize),
    Known(usize),
    Number(i64),
    Sum(Box<Expr>, Box<Expr>),
    Less(Box<Expr>, Box<Expr>),
    Product(Box<Expr>, Box<Expr>),
}

impl std::ops::Add for Expr {
    type Output = Expr;
    fn add(self, other: Expr) -> Expr {
        Expr::Sum(Box::new(self), Box::new(other))
    }
}

impl std::ops::Sub for Expr {
    type Output = Expr;
    fn sub(self, other: Expr) -> Expr {
        Expr::Less(Box::new(self), Box::new(other))
    }
}

impl std::ops::Mul for Expr {
    type Output = Expr;
    fn mul(self, other: Expr) -> Expr {
        Expr::Product(Box::new(self), Box::new(other))
    }
}

impl Expr {
    fn degree(&self) -> usize {
        match self {
            Expr::Number(_) => 0,
            Expr::Cell(_) | Expr::Next(_) | Expr::Known(_) => 1,
            Expr::Sum(a, b) | Expr::Less(a, b) => a.degree().max(b.degree()),
            Expr::Product(a, b) => a.degree() + b.degree(),
        }
    }

    /// The value where `leaf` gives the cells and the numbers.
    pub fn value<E>(&self, leaf: &impl Fn(&Expr) -> E) -> E
    where
        E: std::ops::Add<Output = E> + std::ops::Sub<Output = E> + std::ops::Mul<Output = E>,
    {
        match self {
            Expr::Sum(a, b) => a.value(leaf) + b.value(leaf),
            Expr::Less(a, b) => a.value(leaf) - b.value(leaf),
            Expr::Product(a, b) => a.value(leaf) * b.value(leaf),
            _ => leaf(self),
        }
    }
}

/// What a row sends or, where `times` is negative, receives.
#[derive(Debug)]
pub struct Message {
    /// The number of the bus, and what the message holds.
    pub values: Vec<Expr>,
    pub times: Expr,
}

/// Every rule of a statement, written down.
#[derive(Debug, Default)]
pub struct Rules {
    /// Each is zero on every row.
    pub zeros: Vec<Expr>,
    pub messages: Vec<Message>,
    /// Each committed column past the layout's holds one of these.
    pub factors: Vec<Expr>,
    /// The columns of the layout.
    width: usize,
    /// The periodic column of the rows that the roots hold on. The layout has one where it pads
    /// the trace, and otherwise it comes after the layout's.
    active: usize,
    buses: Vec<Bus>,
}

impl Rules {
    pub fn new(spec: &Spec, layout: &Layout) -> Rules {
        let active = layout.gate.unwrap_or(layout.periodic.len());
        let mut rules = Rules { width: layout.width, active, ..Rules::default() };
        state(spec, layout, &mut rules);
        // Stwo commits no empty tree, so a statement without lookups has a message sent no time.
        if rules.messages.is_empty() {
            let nothing = Expr::Number(0);
            rules.messages.push(Message { values: vec![nothing.clone()], times: nothing });
        }
        rules
    }

    /// `value` with factors of its products committed until its degree is `most`, two at least.
    fn cut(&mut self, value: Expr, most: usize) -> Expr {
        match value {
            Expr::Sum(a, b) => self.cut(*a, most) + self.cut(*b, most),
            Expr::Less(a, b) => self.cut(*a, most) - self.cut(*b, most),
            Expr::Product(a, b) => {
                let [a, b] = [*a, *b].map(|factor| {
                    let factor = self.cut(factor, most);
                    (factor.degree(), factor)
                });
                let whole = a.0 + b.0 <= most;
                let [a, b] = [a, b].map(|(degree, factor)| match whole || degree < 2 {
                    true => factor,
                    false => {
                        self.factors.push(factor.clone());
                        let committed = Expr::Cell(self.width + self.factors.len() - 1);
                        self.zeros.push(committed.clone() - factor);
                        committed
                    }
                });
                a * b
            }
            leaf => leaf,
        }
    }

    fn push(&mut self, bus: Bus, message: Vec<Expr>, times: Expr) {
        let known = self.buses.iter().position(|&own| own == bus);
        let number = known.unwrap_or_else(|| {
            self.buses.push(bus);
            self.buses.len() - 1
        });
        let values = std::iter::once(Expr::Number(number as i64)).chain(message).collect();
        self.messages.push(Message { values, times });
    }
}

impl Row for Rules {
    type Value = Expr;

    fn cell(&self, column: usize) -> Expr {
        Expr::Cell(column)
    }

    fn next(&self, column: usize) -> Expr {
        Expr::Next(column)
    }

    fn known(&self, column: usize) -> Expr {
        Expr::Known(column)
    }

    fn number(&self, number: i64) -> Expr {
        Expr::Number(number)
    }

    fn zero(&mut self, value: Expr) {
        let value = self.cut(value, MOST_DEGREE);
        self.zeros.push(value);
    }

    fn zero_but_last(&mut self, value: Expr) {
        let value = self.cut(value, MOST_DEGREE - 1);
        self.zeros.push(Expr::Known(self.active) * value);
    }

    fn constant(&mut self, column: usize) {
        self.zero_but_last(Expr::Next(column) - Expr::Cell(column));
    }

    fn send(&mut self, bus: Bus, message: Vec<Expr>, times: Times) {
        let times = counted(times);
        self.push(bus, message, times);
    }

    fn receive(&mut self, bus: Bus, message: Vec<Expr>, times: Times) {
        let times = Expr::Number(0) - counted(times);
        self.push(bus, message, times);
    }
}

fn counted(times: Times) -> Expr {
    match times {
        Times::Always => Expr::Number(1),
        Times::Where(flag) => Expr::Known(flag),
        Times::Counted(counts) => Expr::Cell(counts),
    }
}

/// The rules as Stwo evaluates them, against the challenges `drawn` for the messages.
pub struct Component<'a> {
    pub rules: &'a Rules,
    pub known: Vec<PreProcessedColumnId>,
    /// The columns read on the next row as well.
    pub nexts: &'a BTreeSet<usize>,
    pub log_size: u32,
    pub drawn: Messages,
}

impl FrameworkEval for Component<'_> {
    fn log_size(&self) -> u32 {
        self.log_size
    }

    fn max_constraint_log_degree_bound(&self) -> u32 {
        self.log_size + 1
    }

    fn evaluate<E: EvalAtRow>(&self, mut eval: E) -> E {
        let known: Vec<E::F> =
            self.known.iter().map(|id| eval.get_preprocessed_column(id.clone())).collect();
        let columns = 0..self.rules.width + self.rules.factors.len();
        let cells: Vec<Vec<E::F>> = columns
            .map(|column| match self.nexts.contains(&column) {
                true => eval.next_interaction_mask(ORIGINAL_TRACE_IDX, [0, 1]).to_vec(),
                false => vec![eval.next_trace_mask()],
            })
            .collect();
        let at = |expr: &Expr| {
            expr.value(&|leaf: &Expr| match *leaf {
                Expr::Cell(column) => cells[column][0].clone(),
                Expr::Next(column) => cells[column][1].clone(),
                Expr::Known(column) => known[column].clone(),
                Expr::Number(number) => E::F::from(element(number.into())),
                _ => unreachable!("not a leaf"),
            })
        };
        for zero in &self.rules.zeros {
            eval.add_constraint(at(zero));
        }
        for message in &self.rules.messages {
            let values: Vec<E::F> = message.values.iter().map(at).collect();
            let times = E::EF::from(at(&message.times));
            eval.add_to_relation(RelationEntry::new(&self.drawn, times, &values));
        }
        eval.finalize_logup_in_pairs();
        eval
    }
}

/// A whole number modulo the field's prime.
pub fn element(number: i128) -> BaseField {
    BaseField::from_u32_unchecked(number.rem_euclid(P.into()) as u32)
}
