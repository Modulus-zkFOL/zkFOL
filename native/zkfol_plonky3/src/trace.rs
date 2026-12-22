//! The committed trace: the witness, and the columns the layout adds to it.
//!
//! Nothing here checks the witness. Cells that break a rule get the columns that a prover
//! with its checks off would commit, and it is the verifier that has to refuse them.

use p3_field::Field;
use p3_matrix::dense::RowMajorMatrix;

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
        for (k, &(limb, shift)) in query.limbs.iter().enumerate() {
            // A limb runs up to the next one, and the top one takes what is left.
            let bits = query.limbs.get(k + 1).map_or(i64::BITS - shift, |next| next.1 - shift);
            let mask = (1i128 << bits) - 1;
            columns[limb] = columns[query.column]
                .iter()
                .map(|&v| ((i128::from(v) >> shift) & mask) as i64)
                .collect();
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

/// How often each entry of a table of `entries` rows is asked for.
fn counts(asked: impl Iterator<Item = i64>, entries: usize, height: usize) -> Vec<i64> {
    let mut counts = vec![0; height];
    asked
        .filter_map(|entry| usize::try_from(entry).ok().filter(|&entry| entry < entries))
        .for_each(|entry| counts[entry] += 1);
    counts
}

/// The columns as the matrix Plonky3 commits to, a cell `v` as `v` modulo the field's prime.
pub fn matrix<F: Field>(columns: &[Vec<i64>]) -> RowMajorMatrix<F> {
    let cells =
        (0..columns[0].len()).flat_map(|row| columns.iter().map(move |c| F::from_i64(c[row])));
    RowMajorMatrix::new(cells.collect(), columns.len())
}
