//! Proof size and verification latency, measured rather than assumed.
//!
//! The Modulus node carries a zkFOL proof in an Ergo input's spending proof
//! field, which tops out at 65535 bytes, inside a block capped at 512 KiB. Both
//! ceilings are consensus parameters, so the only way to know whether they bind
//! is to prove something and read the byte count off the proof.
//!
//! Proof size here is governed by the trace shape, `num_vars` and the column
//! count, not by how interesting the constraint is, so a simple AIR over a
//! realistically sized trace gives a representative figure. The constraint used
//! is `col0 + col1 = 0` on every row, a real per-row constraint rather than a
//! tautology.
//!
//! Run with:
//!   cargo test --release -- --nocapture --test-threads=1 measure

use crate::runtime::{Op, Spec, SPEC};
use crate::{run, Payload};

/// Prove `col0 + col1 = 0` over `2^num_vars` rows and report the proof size.
fn measure(num_vars: usize, num_cols: usize) -> Result<(usize, f64, f64), String> {
    let rows = 1usize << num_vars;

    *SPEC.lock().unwrap() = Some(Spec {
        num_cols,
        num_public: 1,
        bin_cols: 0,
        shifts: vec![],
        program: vec![Op::Up(0), Op::Up(1), Op::Add],
        lookups: vec![],
        reads: vec![],
    });

    // col0 counts up, col1 is its negation, every other column is zero.
    let mut columns: Vec<Vec<i64>> = Vec::with_capacity(num_cols);
    columns.push((0..rows).map(|i| i as i64).collect());
    columns.push((0..rows).map(|i| -(i as i64)).collect());
    for _ in 2..num_cols {
        columns.push(vec![0i64; rows]);
    }

    let report = run(Payload::I64(columns), vec![], num_vars, 1, false)?;
    Ok((report.proof_bytes, report.prove_ms, report.verify_ms))
}

#[test]
fn proof_size_and_latency() {
    println!();
    println!("backend: zinc-plus, cargo profile release");
    println!(
        "{:>9} {:>10} {:>7} {:>14} {:>12} {:>12}",
        "num_vars", "rows", "cols", "proof_bytes", "prove_ms", "verify_ms"
    );

    // Ergo's ceilings, for reading the table against.
    const INPUT_PROOF_FIELD: usize = 65535;
    const MAX_BLOCK_SIZE: usize = 512 * 1024;

    for &(num_vars, num_cols) in &[(6usize, 4usize), (8, 4), (10, 4), (10, 8), (12, 8)] {
        match measure(num_vars, num_cols) {
            Ok((bytes, prove_ms, verify_ms)) => {
                let fits = if bytes <= INPUT_PROOF_FIELD { "fits" } else { "TOO BIG" };
                let per_block = MAX_BLOCK_SIZE / bytes.max(1);
                println!(
                    "{:>9} {:>10} {:>7} {:>14} {:>12.1} {:>12.1}   {} in the input proof field, ~{} per 512 KiB block",
                    num_vars, 1usize << num_vars, num_cols, bytes, prove_ms, verify_ms, fits, per_block
                );
            }
            Err(e) => println!("{:>9} {:>10} {:>7}   FAILED: {}", num_vars, 1usize << num_vars, num_cols, e),
        }
    }
    println!();
}
