//! The committed trace as Plonky3 takes it.

use p3_field::Field;
use p3_matrix::dense::RowMajorMatrix;

/// The columns as the matrix Plonky3 commits to, a cell `v` as `v` modulo the field's prime.
pub fn matrix<F: Field>(columns: &[Vec<i64>]) -> RowMajorMatrix<F> {
    let cells =
        (0..columns[0].len()).flat_map(|row| columns.iter().map(move |c| F::from_i64(c[row])));
    RowMajorMatrix::new(cells.collect(), columns.len())
}
