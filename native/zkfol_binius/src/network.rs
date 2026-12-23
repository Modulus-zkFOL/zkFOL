//! A network of switches that puts records in any order the prover likes.
//!
//! It is Waksman's: every two records that come in side by side go through a switch, which sends
//! one to the upper half and one to the lower. Each half is put in an order by a network of its
//! own, and switches put the two together again. What comes out is what went in, however they are
//! set, and there is a setting for every order.

use crate::circuit::{Circuit, Value};

/// Words that go through a network together.
pub type Record = Vec<Value>;

/// The records of `records` in another order: a prover's has the one at `order[k]` come out at `k`.
pub fn permuted(circuit: &mut Circuit, records: Vec<Record>, order: &[usize]) -> Vec<Record> {
    let (count, half) = (records.len(), records.len() / 2);
    if count < 2 {
        return records;
    }
    let upper = upper(order);
    let mut records = records.into_iter();
    let mut halves = [Vec::with_capacity(half), Vec::with_capacity(count - half)];
    for k in 0..half {
        let pair = [(); 2].map(|()| records.next().expect("two to a switch"));
        let pair = switched(circuit, pair, !upper[2 * k]);
        halves.iter_mut().zip(pair).for_each(|(half, record)| half.push(record));
    }
    // The odd one out goes through the lower half, on its way in and on its way out.
    halves[1].extend(records);
    let [mut above, mut below] = [true, false].map(|own| {
        let through = order.iter().filter(|&&from| upper[from] == own);
        let order: Vec<usize> = through.map(|from| from / 2).collect();
        let half = std::mem::take(&mut halves[usize::from(!own)]);
        permuted(circuit, half, &order).into_iter()
    });
    let mut out = Vec::with_capacity(count);
    for k in 0..half {
        let pair = [&mut above, &mut below].map(|half| half.next().expect("one from each half"));
        // Every order has a setting with the last switch as it is, so there is none.
        out.extend(match 2 * k + 2 == count {
            true => pair,
            false => switched(circuit, pair, !upper[order[2 * k]]),
        });
    }
    out.extend(below);
    out
}

/// Which records go through the upper half: one of every two that come in side by side, and one of
/// every two that go out so. The last to go out goes through the lower one.
fn upper(order: &[usize]) -> Vec<bool> {
    let mut out = vec![0; order.len()];
    order.iter().enumerate().for_each(|(k, &from)| out[from] = k);
    let mut upper = vec![None; order.len()];
    for &last in order.iter().rev() {
        let mut from = last;
        while upper[from].is_none() {
            upper[from] = Some(false);
            let beside = from ^ 1;
            if beside == order.len() {
                break;
            }
            upper[beside] = Some(true);
            from = order[out[beside] ^ 1];
        }
    }
    upper.into_iter().map(|own| own.expect("every record is some way out")).collect()
}

/// Two records, in this order or `crossed`.
fn switched(circuit: &mut Circuit, [one, other]: [Record; 2], crossed: bool) -> [Record; 2] {
    let mask = circuit.choice(|_| crossed);
    let (one, other) = one
        .iter()
        .zip(&other)
        .map(|(one, other)| {
            let moved = circuit.either(&one.xor(other), &Value::default(), &mask, false);
            (circuit.short(one.xor(&moved)), circuit.short(other.xor(&moved)))
        })
        .unzip();
    [one, other]
}
