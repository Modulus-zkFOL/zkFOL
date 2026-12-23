//! A circuit on words of 64 bits, as Binius64 takes one.
//!
//! It has words that the prover commits, and two kinds of constraint on them: that a word is
//! zero, and that one is the bitwise and of two others. A constraint reads an exclusive-or of
//! words, each shifted up to twice, and pays nothing for it. So a flag is a mask on a whole word,
//! and a sum of two numbers is one constraint that fixes the carries.
//!
//! A prover and a verifier write the same circuit, call for call. The prover has a value for
//! every word it commits and a verifier has none.

use std::collections::HashMap;

use binius_core::constraint_system::{
    AndConstraint, Composition, ConstraintSystem, Shift, ShiftedValueIndex, ValueIndex,
    ValueSegment, ZeroConstraint,
};
use binius_core::word::Word;

/// An exclusive-or of words. A constraint reads it as it is.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Value {
    terms: Vec<ShiftedValueIndex>,
    /// The bits that can be set in it.
    pub may: u64,
}

/// A bit of a word.
#[derive(Clone, Copy, Debug)]
pub struct Bit {
    pub word: ValueIndex,
    pub at: usize,
}

/// The most terms of a value that is read more than once.
const MOST_TERMS: usize = 12;

pub struct Circuit {
    system: ConstraintSystem,
    numbers: HashMap<u64, u32>,
    /// The words that values were named as, by their terms.
    names: HashMap<Vec<ShiftedValueIndex>, ValueIndex>,
    /// The terms of all constraints' operands, which take memory to check.
    terms: usize,
    /// What the committed words are, for a prover.
    words: Option<Vec<Word>>,
    /// The last bit that the prover chose, if its word has more.
    chosen: Option<Bit>,
}

impl Value {
    /// The exclusive-or of two values. What is in both of them cancels.
    pub fn xor(&self, other: &Value) -> Value {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        terms.extend_from_slice(&self.terms);
        let mut own = Value { terms, may: self.may };
        own.toggle(other);
        own
    }

    /// This value, exclusive-or `other`.
    pub fn toggle(&mut self, other: &Value) {
        self.terms.reserve(other.terms.len());
        for term in &other.terms {
            match self.terms.iter().position(|own| own == term) {
                Some(at) => drop(self.terms.swap_remove(at)),
                None => self.terms.push(*term),
            }
        }
        self.may |= other.may;
    }

    /// Whether this is zero whatever the words are.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Whether this is a number that both sides know, and not zero.
    pub fn is_number(&self) -> bool {
        self.word().is_some_and(|word| word.segment() == ValueSegment::Constant)
    }

    /// The word that this is, if it is one as it stands.
    fn word(&self) -> Option<ValueIndex> {
        match self.terms[..] {
            [term] if term.is_unshifted() => Some(term.value_index),
            _ => None,
        }
    }

    /// This behind one more shift, unless a term of it has two that do not make one with it.
    fn behind(&self, shift: Shift) -> Option<Value> {
        if shift.is_identity() {
            return Some(self.clone());
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for term in &self.terms {
            let (word, [first, second]) = (term.value_index, term.shift_seq);
            let last = match Shift::compose(second, shift) {
                Composition::Single(last) => last,
                Composition::Zero => continue,
                Composition::Pair => return None,
            };
            terms.push(match Shift::compose(first, last) {
                Composition::Single(only) => ShiftedValueIndex::single(word, only),
                Composition::Zero => continue,
                Composition::Pair => ShiftedValueIndex::new(word, [first, last]),
            });
        }
        Some(Value { terms, may: shift.apply(Word(self.may)).0 })
    }
}

impl Bit {
    /// The bit alone, as the lowest of a word.
    pub fn low(self) -> Value {
        twice(self.word, Shift::sll(63 - self.at), Shift::srl(63))
    }

    /// The bit in all 64 places.
    pub fn mask(self) -> Value {
        twice(self.word, Shift::sll(63 - self.at), Shift::sar(63))
    }
}

/// A word behind two shifts, `first` first.
fn twice(word: ValueIndex, first: Shift, then: Shift) -> Value {
    let shifted = plain(word, u64::MAX).behind(first).and_then(|value| value.behind(then));
    shifted.expect("a word takes two shifts")
}

/// A word of the circuit, with no bit set that `may` has not.
pub fn plain(word: ValueIndex, may: u64) -> Value {
    Value { terms: vec![ShiftedValueIndex::plain(word)], may }
}

impl Circuit {
    /// A circuit with nothing in it, for a prover that has `values` for its words or for a
    /// verifier.
    pub fn new(values: bool) -> Circuit {
        let mut circuit = Circuit {
            system: ConstraintSystem {
                constants: Vec::new(),
                n_inout: 0,
                n_private: 0,
                zero_constraints: Vec::new(),
                and_constraints: Vec::new(),
                imul_constraints: Vec::new(),
                bmul_constraints: Vec::new(),
            },
            numbers: HashMap::new(),
            names: HashMap::new(),
            terms: 0,
            words: values.then(Vec::new),
            chosen: None,
        };
        // Binius64 wants two words that the verifier knows, or two that it does not.
        for number in [1, u64::MAX] {
            circuit.number(number);
        }
        circuit
    }

    /// The constraints, and for a prover the committed words.
    pub fn finish(self) -> (ConstraintSystem, Option<Vec<Word>>) {
        (self.system, self.words)
    }

    /// The words, those that both sides know with the committed ones, the constraints of the kind
    /// there are more of, and the terms of their operands.
    pub fn size(&self) -> (usize, usize, usize) {
        let ConstraintSystem { constants, n_private, zero_constraints, and_constraints, .. } =
            &self.system;
        let constraints = zero_constraints.len().max(and_constraints.len());
        (constants.len() + n_private, constraints, self.terms)
    }

    /// How many words the prover has committed.
    pub fn committed(&self) -> usize {
        self.system.n_private
    }

    /// Whether this is a prover's circuit, with values for its words.
    pub fn proves(&self) -> bool {
        self.words.is_some()
    }

    /// A number that both sides know.
    pub fn number(&mut self, number: u64) -> Value {
        if number == 0 {
            return Value::default();
        }
        let constants = &mut self.system.constants;
        let at = *self.numbers.entry(number).or_insert_with(|| {
            constants.push(Word(number));
            constants.len() as u32 - 1
        });
        plain(ValueIndex::constant(at), number)
    }

    /// What a prover's words make `value`.
    pub fn read(&self, value: &Value) -> u64 {
        let word = |at: ValueIndex| match at.segment() {
            ValueSegment::Constant => self.system.constants[at.index() as usize],
            _ => self.words.as_ref().expect("a prover's circuit")[at.index() as usize],
        };
        let terms = value.terms.iter();
        let terms =
            terms.map(|term| term.outer().apply(term.inner().apply(word(term.value_index))));
        terms.fold(0, |sum, term| sum ^ term.0)
    }

    /// A word that the prover commits, which is `word` for an honest one. No constraint holds it
    /// to anything yet, `may` included.
    pub fn commit(&mut self, may: u64, word: impl FnOnce(&Circuit) -> u64) -> Value {
        let at = ValueIndex::private(self.system.n_private as u32);
        self.system.n_private += 1;
        if self.words.is_some() {
            let word = word(self);
            self.words.iter_mut().for_each(|words| words.push(Word(word)));
        }
        plain(at, may)
    }

    /// Ask that `value` is zero.
    pub fn zero(&mut self, value: Value) {
        if !value.terms.is_empty() {
            self.terms += value.terms.len();
            self.system.zero_constraints.push(ZeroConstraint([value.terms]));
        }
    }

    /// Ask that `a & b` is `both`.
    fn and(&mut self, a: Value, b: Value, both: Value) {
        let sides = [a, b, both].map(|value| value.terms);
        self.terms += sides.iter().map(Vec::len).sum::<usize>();
        self.system.and_constraints.push(AndConstraint(sides));
    }

    /// `value` as one word, committed the first time it is not one as it stands.
    pub fn named(&mut self, value: &Value) -> (ValueIndex, Value) {
        if let Some(word) = value.word() {
            return (word, value.clone());
        }
        if let Some(&word) = self.names.get(&value.terms) {
            return (word, plain(word, value.may));
        }
        let named = self.commit(value.may, |own| own.read(value));
        self.zero(named.xor(value));
        let word = named.terms[0].value_index;
        self.names.insert(value.terms.clone(), word);
        (word, named)
    }

    /// `value`, as one word where it has many terms. Each of them costs wherever it is read.
    pub fn short(&mut self, value: Value) -> Value {
        match value.terms.len() > MOST_TERMS {
            true => self.named(&value).1,
            false => value,
        }
    }

    /// `value` behind a shift. Where that is one too many for it, it is named first.
    pub fn shifted(&mut self, value: &Value, shift: Shift) -> Value {
        let shifted = value.behind(shift);
        shifted.unwrap_or_else(|| self.named(value).1.behind(shift).expect("a word has no shift"))
    }

    /// `a + b` modulo `2^64`.
    pub fn sum(&mut self, a: &Value, b: &Value) -> Value {
        if a.may & b.may == 0 {
            return a.xor(b);
        }
        let [a, b] = [a, b].map(|side| self.short(side.clone()));
        // The carry out of every bit, which goes into the next one up.
        let out = self.commit(u64::MAX, |own| {
            let (a, b) = (own.read(&a), own.read(&b));
            let sum = a.wrapping_add(b);
            a & b | (a | b) & !sum
        });
        let into = self.shifted(&out, Shift::sll(1));
        self.and(a.xor(&into), b.xor(&into), out.xor(&into));
        let most =
            a.may.checked_add(b.may).map_or(u64::MAX, |most| u64::MAX >> most.leading_zeros());
        Value { may: most, ..a.xor(&b).xor(&into) }
    }

    /// `x` in the places where `mask` is set, and `y` in the others. The `last` one of a chain is
    /// asked to be zero, and nothing is committed for it.
    pub fn either(&mut self, x: &Value, y: &Value, mask: &Value, last: bool) -> Value {
        let [x, y] = [x, y].map(|value| self.short(value.clone()));
        let differ = x.xor(&y);
        // Where the two are one value, or the mask is none, it is the second.
        if differ.is_zero() || mask.is_zero() {
            return match last {
                true => {
                    self.zero(y);
                    Value::default()
                }
                false => y,
            };
        }
        let either = match last {
            true => Value::default(),
            false => self.commit(x.may | y.may, |own| {
                let [x, y, mask] = [&x, &y, mask].map(|value| own.read(value));
                x & mask | y & !mask
            }),
        };
        let both = y.xor(&either);
        self.and(differ, mask.clone(), both);
        either
    }

    /// A bit that the prover chooses, in all 64 places.
    pub fn choice(&mut self, choice: impl FnOnce(&Circuit) -> bool) -> Value {
        let choice = self.words.is_some() && choice(self);
        let bit = match self.chosen {
            Some(Bit { word, at }) if at < 63 => Bit { word, at: at + 1 },
            _ => {
                let word = self.commit(u64::MAX, |_| 0);
                Bit { word: word.terms[0].value_index, at: 0 }
            }
        };
        if let Some(words) = &mut self.words {
            words[bit.word.index() as usize].0 |= u64::from(choice) << bit.at;
        }
        self.chosen = Some(bit);
        bit.mask()
    }
}
