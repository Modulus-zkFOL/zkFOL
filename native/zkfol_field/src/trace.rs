//! The committed trace: the witness, and the columns the layout adds to it.
//!
//! Nothing here checks the witness. Cells that break a rule get the columns that a prover
//! with its checks off would commit, and it is the verifier that has to refuse them.

use crate::layout::{padded, Layout};

/// The committed columns for `cells`, the trace's own.
pub fn columns(layout: &Layout, cells: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let rows = cells[0].len();
    let mut columns: Vec<Vec<i64>> =
        cells.iter().map(|cells| padded(cells, layout.height).collect()).collect();
    columns.resize(layout.width, vec![0; layout.height]);

    for copy in &layout.copies {
        let cells = cells[copy.source][copy.amount..rows].to_vec();
        columns[copy.column][..cells.len()].copy_from_slice(&cells);
    }
    for query in layout.tables.iter().flat_map(|table| &table.queries) {
        for (k, &(column, shift)) in query.limbs.iter().enumerate() {
            let next = query.limbs.get(k + 1).map(|next| next.1);
            columns[column] =
                columns[query.column].iter().map(|&cell| limb(cell, shift, next)).collect();
        }
    }
    for table in &layout.tables {
        let asked = table.queries.iter().flat_map(|query| {
            (0..layout.height).map(|row| {
                let limbs = query.limbs.iter().map(|&(limb, shift)| columns[limb][row] << shift);
                columns[query.column][row] - limbs.sum::<i64>()
            })
        });
        columns[table.counts] = counts(asked, 1 << table.bits, layout.height);
    }
    for memory in &layout.memories {
        let asked = memory.reads.iter().flat_map(|(bits, _)| {
            (0..layout.height).map(|row| {
                let bits = bits.iter().enumerate();
                bits.map(|(k, &bit)| columns[bit][row] << k).sum::<i64>()
            })
        });
        columns[memory.counts] = counts(asked, rows, layout.height);
    }
    columns
}

/// The limb of `cell`, by the 64 bits it is written in, from the bit `shift`. It runs up to
/// where the `next` one begins, and the top one takes what is left.
pub fn limb(cell: i64, shift: u32, next: Option<u32>) -> i64 {
    let bits = next.unwrap_or(i64::BITS) - shift;
    (i128::from(cell) >> shift & ((1 << bits) - 1)) as i64
}

/// How often each entry of a table of `entries` rows is asked for.
fn counts(asked: impl Iterator<Item = i64>, entries: usize, height: usize) -> Vec<i64> {
    let mut counts = vec![0; height];
    asked
        .filter_map(|entry| usize::try_from(entry).ok().filter(|&entry| entry < entries))
        .for_each(|entry| counts[entry] += 1);
    counts
}
