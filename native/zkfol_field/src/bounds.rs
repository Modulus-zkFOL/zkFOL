//! Bounds: what keeps a statement's integer meaning in a field.
//!
//! A field prover's statement gives every column a [`Bound`]. [`check`] decides, from the
//! program and the bounds alone, that no constraint can hold modulo `p` without holding over
//! the integers. That is Cond(p) of `analysis/FINITE_FIELDS.md`, Theorem 6, with a width for
//! each column. On the binary field `p` is `2^64`, the words that prover computes with, and no
//! prime: there a product can vanish where no factor does, so that prover asks of a root that
//! one of its factors vanishes. These are the conditions:
//!
//! - (C1) every cell is a number below `p`, and every element of the field names one such.
//!   So a shift, a tie, a read or a multiset, which only compare cells, compares integers;
//! - (C2) the trace is shorter than `p`, which every trace a [`Spec`] may have is;
//! - (C3) every factor of every root stays strictly between `-p` and `p`, by interval
//!   arithmetic over the bounds, so it vanishes modulo `p` only where it vanishes;
//! - (C4) a range check is a Word lookup, on the column or on limbs that a root adds up, so it
//!   is held by the others.
//!
//! It trusts nothing that wrote the bounds. [`plan`] is the prover's side, and a careless
//! plan costs it a refusal, never a false statement.
//!
//! # What the bounds tell a reader
//!
//! The bounds are in the statement, so they are public even when the proof is private. This
//! is how [`plan`] writes them:
//!
//! - a Word column gets its lookup's width, and a read's address bits are Boolean, as the
//!   spec has them already;
//! - so are the columns that a root adds up to 1, which is what clause selectors are;
//! - every other column may hold any element of the field, which takes nothing to check;
//! - where a constraint could wrap at those widths, the columns it reads are narrowed until
//!   it cannot, and then they get back what it leaves them.
//!
//! For a private proof the columns are narrowed to one width, at which the constraint takes
//! half of the field if it can. They get the rest back a bit at a time and in turn, those
//! that the constraint multiplies by least before the others. So the bounds follow from the
//! spec and the field, and tell nothing else. A witness with a cell past its bound is refused,
//! though a plain proof might take it.
//!
//! A plain proof opens cells of the trace's encoding, so there the bounds may follow the
//! witness, for fewer committed columns. A Word column gets no more limbs of
//! [`Spec::limb_bits`] bits than its largest cell fills. A column that a constraint narrows
//! gets what its largest cell needs, and then back all that it had, or the rest of its last
//! limb. On the binary field a column of zeros and ones is Boolean, which takes a bit a cell.
//!
//! The trace's length and the public columns are in the spec, and are public with it.

use std::collections::{BTreeMap, BTreeSet};
use std::iter::once;
use std::ops::{Add, Mul};

use ethnum::I256;

use crate::spec::{eval, Lookup, Op, Spec};
use crate::{Field, Options, Refusal};

/// What a column's cells are held to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    /// The verifier has the cells.
    Public,
    /// Every cell lies in `[0, 2^bits)`. One bit is a Boolean column. As many bits as the
    /// modulus has hold of every element of the field, so that is no check at all. Any other
    /// bound is of 63 bits at the most, as many as a cell of a witness can have.
    Bits(u32),
}

/// Refuse unless every cell is bounded and no constraint can wrap in `field`.
pub fn check(spec: &Spec, bounds: &[Bound], field: Field) -> Result<(), Refusal> {
    let limits = limits(spec, field);
    for (column, cells) in spec.public.iter().enumerate() {
        hold(column, cells, top(limits[column], field))?;
    }
    for (column, (bound, &limit)) in bounds.iter().zip(&limits).enumerate() {
        if let Bound::Bits(bits) = *bound {
            let limit = if bits < field.bits() { limit.min(longest(field)) } else { limit };
            if bits > limit {
                return Err(Refusal::BoundTooWide { column, bits, limit });
            }
        }
    }
    let mut values = spec.selected.iter().flat_map(|group| &group.values);
    if let Some(&value) = values.find(|&&value| I256::from(value) >= field.modulus()) {
        return Err(Refusal::ValueOutOfRange { value });
    }
    let tops: Vec<I256> = bounds
        .iter()
        .enumerate()
        .map(|(column, bound)| match *bound {
            Bound::Public => most(&spec.public[column]),
            Bound::Bits(bits) => top(bits, field),
        })
        .collect();
    for root in 0..spec.program.num_roots() {
        let mut factors = spec.program.factors(root);
        let modulus = field.modulus();
        if factors.any(|factor| !interval(spec, |column| tops[column], factor).within(modulus)) {
            return Err(Refusal::ConstraintWraps { root });
        }
    }
    Ok(())
}

/// The bounds a prover states for `witness`, the columns after the public ones.
///
/// They hold `witness` and pass [`check`]. For a plain proof there are such bounds whenever
/// the exact bit lengths of its columns would do. For a private one they do not depend on
/// it. The module says what they tell a reader.
pub fn plan(spec: &Spec, witness: &[Vec<i64>], options: &Options) -> Result<Vec<Bound>, Refusal> {
    let Options { field, private, .. } = *options;
    let public: Vec<I256> = spec.public.iter().map(|cells| most(cells)).collect();
    let columns = || spec.public.iter().chain(witness);
    let holds = |bits: &[u32]| {
        let tops = bits.iter().map(|&bits| top(bits, field));
        columns().zip(tops).enumerate().try_for_each(|(c, (cells, top))| hold(c, cells, top))
    };
    // Whether a factor keeps to one part in `room` of what the field has room for.
    let fits = |bits: &[u32], factor, room| {
        let top = |c: usize| public.get(c).copied().unwrap_or_else(|| top(bits[c], field));
        interval(spec, top, factor).within(field.modulus() / room)
    };

    let mut bits = limits(spec, field);
    holds(&bits)?;
    let needs: Vec<u32> = columns().map(|cells| bit_length(most(cells)).max(1)).collect();
    for flag in flags(spec) {
        if flag >= public.len() && (private || needs[flag] == 1) {
            bits[flag] = 1;
        }
    }
    if !private {
        if field == Field::Binary {
            // On words a Boolean column takes the least room of all, 64 cells to a word.
            let single = bits.iter_mut().zip(&needs).filter(|(_, &needs)| needs == 1);
            single.for_each(|(bits, _)| *bits = 1);
        }
        for &Lookup { column, .. } in &spec.lookups {
            let limbs = needs[column].next_multiple_of(spec.limb_bits());
            bits[column] = bits[column].min(limbs);
        }
    }
    let longest = longest(field);
    for root in 0..spec.program.num_roots() {
        for factor in spec.program.factors(root) {
            if fits(&bits, factor, 1) {
                continue;
            }
            let read: BTreeSet<usize> = factor
                .iter()
                .filter_map(|&op| Some(spec.source(op)?.column))
                .filter(|&column| column >= public.len())
                .collect();
            let before = bits.clone();
            if private {
                let widths = |room| (1..=longest).rev().map(move |width| (room, width));
                let narrowed = widths(2).chain(widths(1)).find(|&(room, width)| {
                    read.iter().for_each(|&column| bits[column] = width.min(before[column]));
                    fits(&bits, factor, room)
                });
                narrowed.ok_or(Refusal::ConstraintWraps { root })?;
                // What one more of a column adds, in bits. The bits of the lightest cost least.
                let weight = |column: usize| {
                    let Interval(ends) = interval(spec, |c| (c == column).into(), factor);
                    ends.map_or(0, |(lo, hi)| bit_length(hi.saturating_sub(lo)))
                };
                let mut alike: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
                read.iter().for_each(|&c| alike.entry(weight(c)).or_default().push(c));
                for mut growing in alike.into_values() {
                    while !growing.is_empty() {
                        growing.retain(|&column| {
                            bits[column] += 1;
                            let taken = bits[column] <= longest || bits[column] == field.bits();
                            let grows =
                                taken && bits[column] <= before[column] && fits(&bits, factor, 1);
                            bits[column] -= u32::from(!grows);
                            grows
                        });
                    }
                }
            } else {
                read.iter().for_each(|&column| bits[column] = needs[column]);
                if !fits(&bits, factor, 1) {
                    return Err(Refusal::ConstraintWraps { root });
                }
                for column in read {
                    let limbs = needs[column].next_multiple_of(spec.limb_bits());
                    let limbs = limbs.min(before[column]).min(longest);
                    for width in once(before[column]).chain((needs[column]..=limbs).rev()) {
                        bits[column] = width;
                        if fits(&bits, factor, 1) {
                            break;
                        }
                    }
                }
            }
        }
    }
    holds(&bits)?;
    let bound = |(column, &bits)| match column < public.len() {
        true => Bound::Public,
        false => Bound::Bits(bits),
    };
    Ok(bits.iter().enumerate().map(bound).collect())
}

/// The most bits each column may be bounded to: the modulus's own, within its lookups, and
/// one for a read's address bit.
fn limits(spec: &Spec, field: Field) -> Vec<u32> {
    let mut limits = vec![field.bits(); spec.num_cols];
    for lookup in &spec.lookups {
        limits[lookup.column] = limits[lookup.column].min(lookup.width);
    }
    spec.reads.iter().flat_map(|read| &read.bits).for_each(|&column| limits[column] = 1);
    limits
}

/// The most bits that a column can be held to. No cell of a witness has more, so past those a
/// bound is worth nothing but leaving the column unchecked, and a prover cuts no wider one.
fn longest(field: Field) -> u32 {
    field.bits().min(i64::BITS) - 1
}

/// The largest number below the modulus that `bits` bits spell.
fn top(bits: u32, field: Field) -> I256 {
    match bits < field.bits() {
        true => (I256::ONE << bits) - 1,
        false => field.modulus() - 1,
    }
}

/// Refuse a cell outside `[0, most]`.
fn hold(column: usize, cells: &[i64], most: I256) -> Result<(), Refusal> {
    match cells.iter().position(|&cell| !(I256::ZERO..=most).contains(&I256::from(cell))) {
        Some(row) => Err(Refusal::CellOutOfRange { column, row, value: cells[row], most }),
        None => Ok(()),
    }
}

/// The largest of `cells`.
fn most(cells: &[i64]) -> I256 {
    cells.iter().copied().max().map_or(I256::ZERO, I256::from)
}

fn bit_length(value: I256) -> u32 {
    I256::BITS - value.leading_zeros()
}

/// The columns that a root adds up to 1, as one does the selectors of a disjunction's
/// clauses. No cell is negative, so on every row but the last none of them can be more.
fn flags(spec: &Spec) -> Vec<usize> {
    let sum = |op: &Op| matches!(op, Op::Up(_) | Op::Add | Op::Const(-1));
    let less = |op: &&Op| matches!(op, Op::Const(_));
    (0..spec.program.num_roots())
        .filter_map(|root| {
            let mut factors = spec.program.factors(root);
            factors.next().filter(|_| factors.next().is_none())
        })
        .filter(|ops| ops.iter().all(sum) && ops.iter().filter(less).count() == 1)
        .flat_map(|ops| ops.iter().filter_map(|&op| Some(spec.source(op)?.column)))
        .collect()
}

/// The interval a program's value lies in, for cells from 0 to the `top` of their column. A
/// shift reads a cell of its column or zero.
fn interval(spec: &Spec, top: impl Fn(usize) -> I256, ops: &[Op]) -> Interval {
    let leaf = |op| match (op, spec.source(op)) {
        (Op::Const(k), _) => Interval(Some((k.into(), k.into()))),
        (_, Some(shift)) => Interval(Some((I256::ZERO, top(shift.column)))),
        _ => unreachable!("a leaf is a constant or reads a column"),
    };
    eval(ops, leaf).pop().expect("a factor leaves one value")
}

/// A closed interval of integers, or nothing known once an end leaves `I256`.
#[derive(Clone, Copy, Debug)]
struct Interval(Option<(I256, I256)>);

impl Interval {
    /// Whether every value lies strictly between `-limit` and `limit`.
    fn within(self, limit: I256) -> bool {
        self.0.is_some_and(|(lo, hi)| -limit < lo && hi < limit)
    }
}

impl Add for Interval {
    type Output = Interval;

    fn add(self, other: Interval) -> Interval {
        Interval(
            self.0
                .zip(other.0)
                .and_then(|((a, b), (c, d))| Some((a.checked_add(c)?, b.checked_add(d)?))),
        )
    }
}

impl Mul for Interval {
    type Output = Interval;

    fn mul(self, other: Interval) -> Interval {
        Interval(self.0.zip(other.0).and_then(|((a, b), (c, d))| {
            let ends =
                [a.checked_mul(c)?, a.checked_mul(d)?, b.checked_mul(c)?, b.checked_mul(d)?];
            Some((ends.into_iter().min()?, ends.into_iter().max()?))
        }))
    }
}
