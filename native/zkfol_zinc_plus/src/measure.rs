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

use std::sync::Mutex;

use crate::runtime::{Op, Spec};
use crate::{proved, Payload};

/// The serialized bytes of the last proof produced, for measuring what they
/// compress to. Written by the `prove_verify!` macro under `cfg(test)`.
pub static LAST_PROOF: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// Prove `col0 + col1 = 0` over `2^num_vars` rows and report the proof size.
fn measure(num_vars: usize, num_cols: usize) -> Result<(usize, f64, f64), String> {
    measure_at(num_vars, num_cols, None)
}

/// As `measure`, but committing each polynomial as a `row_len`-wide matrix.
fn measure_at(
    num_vars: usize,
    num_cols: usize,
    row_len: Option<usize>,
) -> Result<(usize, f64, f64), String> {
    let rows = 1usize << num_vars;

    let spec = Spec {
        num_cols,
        num_public: 1,
        shifts: vec![],
        program: vec![Op::Up(0), Op::Up(1), Op::Add],
        word_lookups: vec![],
        selected: vec![],
        permuted: vec![],
        point_ties: vec![],
        reads: vec![],
    };

    // col0 counts up, col1 is its negation, every other column is zero.
    let mut columns: Vec<Vec<i64>> = Vec::with_capacity(num_cols);
    columns.push((0..rows).map(|i| i as i64).collect());
    columns.push((0..rows).map(|i| -(i as i64)).collect());
    for _ in 2..num_cols {
        columns.push(vec![0i64; rows]);
    }

    let report = proved(spec, Payload::I64(columns), num_vars, row_len)?;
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

/// Sweep the Zip+ commitment aspect ratio at a fixed trace.
///
/// A polynomial committed as a single row of `poly_size` makes the proof carry
/// a `combined_row` of `poly_size` wide-integer entries, linear in trace length.
/// Splitting the same coefficients into `poly_size / row_len` rows shortens that
/// vector and lengthens the `NUM_COLUMN_OPENINGS` column openings instead. This
/// measures where the two meet, which is the shape that `balanced_row_len` in
/// `config.rs` picks by default.
#[test]
fn aspect_ratio_sweep() {
    println!();
    println!("backend: zinc-plus, cargo profile release");
    for &(num_vars, num_cols) in &[(8usize, 8usize), (10, 8), (12, 8), (14, 8), (16, 8)] {
        let poly_size = 1usize << num_vars;
        println!();
        println!("trace {} rows x {} cols (poly_size {})", poly_size, num_cols, poly_size);
        println!(
            "{:>9} {:>9} {:>14} {:>12} {:>12}",
            "row_len", "num_rows", "proof_bytes", "prove_ms", "verify_ms"
        );
        let mut row_len = 64usize;
        // Past MAX_SAFE_ROW_LEN the encoder overflows rather than returning, so the
        // sweep would abort instead of printing a row.
        while row_len <= poly_size.min(crate::config::MAX_SAFE_ROW_LEN) {
            match measure_at(num_vars, num_cols, Some(row_len)) {
                Ok((bytes, prove_ms, verify_ms)) => println!(
                    "{:>9} {:>9} {:>14} {:>12.1} {:>12.1}",
                    row_len, poly_size / row_len, bytes, prove_ms, verify_ms
                ),
                Err(e) => println!("{:>9} {:>9}   FAILED: {}", row_len, poly_size / row_len, e),
            }
            row_len *= 2;
        }
    }
    println!();
}

/// Every cell width proves and verifies at the shape `balanced_row_len` picks.
///
/// `measure` only ever exercises the i64 tier; the wide tiers reach the same
/// setup through `run`, so they need a statement of their own to stand behind
/// the default shape.
#[test]
fn every_tier_verifies_at_the_default_shape() {
    const NUM_VARS: usize = 10;
    const COLS: usize = 4;
    let rows = 1usize << NUM_VARS;

    // col0 - col1 = 0, both columns counting up so no cell is negative.
    let spec = Spec {
        num_cols: COLS,
        num_public: 1,
        shifts: vec![],
        program: vec![Op::Up(0), Op::Up(1), Op::Const(-1), Op::Mul, Op::Add],
        word_lookups: vec![],
        selected: vec![],
        permuted: vec![],
        point_ties: vec![],
        reads: vec![],
    };

    let payload = |tier: &str| match tier {
        "i64" => Payload::I64(counting(rows, COLS, |i| i as i64, 0)),
        "int768" => Payload::Big(counting(rows, COLS, limb(12), vec![0; 12])),
        _ => Payload::Huge(counting(rows, COLS, limb(110), vec![0; 110])),
    };

    println!();
    for tier in ["i64", "int768", "int7040"] {
        let chosen = proved(spec.clone(), payload(tier), NUM_VARS, None)
            .unwrap_or_else(|e| panic!("{tier} tier: {e}"));
        println!(
            "{:>8}  default shape: {:>8} bytes, prove {:>6.1} ms, verify {:>5.1} ms",
            tier, chosen.proof_bytes, chosen.prove_ms, chosen.verify_ms
        );
        let mut row_len = 64usize;
        while row_len <= rows {
            let at = proved(spec.clone(), payload(tier), NUM_VARS, Some(row_len))
                .map(|r| r.proof_bytes.to_string())
                .unwrap_or_else(|e| format!("FAILED: {e}"));
            let mark = if at == chosen.proof_bytes.to_string() { "  <- chosen" } else { "" };
            println!("{:>8}  row_len {:>6}: {:>8}{}", "", row_len, at, mark);
            row_len *= 2;
        }
    }
    println!();
}

/// Two columns counting up and the rest zero, at whatever cell the tier takes.
fn counting<C: Clone>(rows: usize, cols: usize, cell: impl Fn(usize) -> C, zero: C) -> Vec<Vec<C>> {
    let up: Vec<C> = (0..rows).map(cell).collect();
    let mut columns = vec![up.clone(), up];
    columns.resize(cols, vec![zero; rows]);
    columns
}

/// The little-endian limb spelling of a small non-negative number.
fn limb(width: usize) -> impl Fn(usize) -> Vec<u64> {
    move |i| {
        let mut cell = vec![0u64; width];
        cell[0] = i as u64;
        cell
    }
}

/// What a proof compresses to.
///
/// The Zinc+ paper (ePrint 2026/855, Table 4) reports every proof size
/// compressed, and puts the ratio at about 2x with zstd-3. Modulus cares
/// because Ergo's input proof field tops out at 65535 bytes, so the ratio
/// decides whether a proof rides in the transaction or has to travel in the
/// block's proofs section. zstd is not installed here; gzip and xz are, and
/// both bracket zstd-3.
#[test]
fn how_far_a_proof_compresses() {
    println!();
    println!(
        "{:>9} {:>7} {:>12} {:>12} {:>7} {:>12} {:>7}",
        "num_vars", "cols", "raw", "gzip -6", "ratio", "xz -6", "ratio"
    );
    for &(num_vars, num_cols) in &[(8usize, 4usize), (10, 4), (12, 8)] {
        measure(num_vars, num_cols).expect("prove");
        let raw = LAST_PROOF.lock().unwrap().clone();
        assert!(!raw.is_empty(), "the macro did not capture the proof");
        let gz = squeezed("gzip", &["-6", "-c"], &raw).unwrap_or(0);
        let xz = squeezed("xz", &["-6", "-c"], &raw).unwrap_or(0);
        println!(
            "{:>9} {:>7} {:>12} {:>12} {:>6.2}x {:>12} {:>6.2}x",
            num_vars,
            num_cols,
            raw.len(),
            gz,
            raw.len() as f64 / gz.max(1) as f64,
            xz,
            raw.len() as f64 / xz.max(1) as f64
        );
    }
    println!();
}

/// The commitment shape never exceeds what the encoder survives.
///
/// `balanced_row_len` reaches for roughly `16 * sqrt(poly_size * cols)`, which
/// would pass `MAX_SAFE_ROW_LEN` at a few million trace rows. Past it the
/// radix-8 butterfly overflows: a panic with checks on, and without them a
/// codeword the verifier rejects for proximity, which is a much worse way to
/// find out.
#[test]
fn the_default_shape_stays_inside_the_encoder() {
    for num_vars in 6..=24 {
        for cols in [1usize, 4, 8, 32] {
            let poly_size = 1usize << num_vars;
            let row_len = crate::config::balanced_row_len_for_test(poly_size, cols);
            assert!(
                row_len <= crate::config::MAX_SAFE_ROW_LEN,
                "num_vars {num_vars}, {cols} cols picked row_len {row_len}"
            );
            assert!(row_len <= poly_size, "row_len {row_len} exceeds poly_size {poly_size}");
        }
    }
}

/// Where the IPRS encoder actually stops, at each cell width.
///
/// `MAX_SAFE_ROW_LEN` is one flat number for all three tiers, chosen as the
/// widest row measured to survive. Whether that is the real bound, or merely
/// the widest anyone tried, is a question for measurement rather than for the
/// constant's own docstring. Wide cells carry bigger values into the same
/// butterfly, so the bound could well be tighter for them, not looser.
#[test]
fn where_the_encoder_stops_at_each_cell_width() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    const NUM_VARS: usize = 16; // 65536 cells, enough to ask for a wide row
    const COLS: usize = 4;
    let rows = 1usize << NUM_VARS;

    let spec = Spec {
        num_cols: COLS,
        num_public: 1,
        shifts: vec![],
        program: vec![Op::Up(0), Op::Up(1), Op::Const(-1), Op::Mul, Op::Add],
        word_lookups: vec![],
        selected: vec![],
        permuted: vec![],
        point_ties: vec![],
        reads: vec![],
    };

    // The panics are the answer here, so stop them printing a backtrace each.
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));

    println!();
    for tier in ["i64", "int768", "int7040"] {
        let mut widest = 0usize;
        let mut first_failure = None;
        let mut row_len = 64usize;
        while row_len <= rows {
            let payload = || match tier {
                "i64" => Payload::I64(counting(rows, COLS, |i| i as i64, 0)),
                "int768" => Payload::Big(counting(rows, COLS, limb(12), vec![0; 12])),
                _ => Payload::Huge(counting(rows, COLS, limb(110), vec![0; 110])),
            };
            let outcome = catch_unwind(AssertUnwindSafe(|| {
                proved(spec.clone(), payload(), NUM_VARS, Some(row_len))
            }));
            match outcome {
                Ok(Ok(_)) => widest = row_len,
                Ok(Err(e)) => {
                    if first_failure.is_none() {
                        first_failure = Some(format!("{row_len}: refused, {e}"));
                    }
                }
                Err(_) => {
                    if first_failure.is_none() {
                        first_failure = Some(format!("{row_len}: panicked"));
                    }
                }
            }
            row_len *= 2;
        }
        println!(
            "{:>8}  widest row_len that encodes and verifies: {:>7}   first failure: {}",
            tier,
            widest,
            first_failure.unwrap_or_else(|| "none".to_string())
        );
    }
    std::panic::set_hook(previous);
    println!();
}

/// A real statement's UAIR, as Elixir dumped it: what the NIF would receive.
pub(crate) struct Dumped {
    pub(crate) spec: Spec,
    pub(crate) columns: Vec<Vec<i64>>,
    pub(crate) num_vars: usize,
}

/// Parse the dump: whitespace-separated tokens, each section a label and a
/// count. Written by `Dump.render/1` on the Elixir side.
pub(crate) fn parse_dump(text: &str) -> Dumped {
    fn word<'a>(tokens: &[&'a str], at: &mut usize) -> &'a str {
        let t = tokens[*at];
        *at += 1;
        t
    }
    fn number(tokens: &[&str], at: &mut usize) -> i64 {
        let t = word(tokens, at);
        t.parse().unwrap_or_else(|_| panic!("not a number: {t}"))
    }
    fn labelled(tokens: &[&str], at: &mut usize, label: &str) -> usize {
        assert_eq!(word(tokens, at), label, "expected section {label}");
        number(tokens, at) as usize
    }
    fn cells(tokens: &[&str], at: &mut usize) -> Vec<(u32, u32)> {
        (0..number(tokens, at))
            .map(|_| (number(tokens, at) as u32, number(tokens, at) as u32))
            .collect()
    }

    let tokens: Vec<&str> = text.split_whitespace().collect();
    let tokens = tokens.as_slice();
    let mut at = 0usize;

    let num_cols = labelled(tokens, &mut at, "num_cols");
    let num_public = labelled(tokens, &mut at, "num_public");
    let num_vars = labelled(tokens, &mut at, "num_vars");

    let shifts = (0..labelled(tokens, &mut at, "shifts"))
        .map(|_| (number(tokens, &mut at) as usize, number(tokens, &mut at) as usize))
        .collect();

    let program = (0..labelled(tokens, &mut at, "program"))
        .map(|_| {
            let op = word(tokens, &mut at).to_string();
            let arg = number(tokens, &mut at);
            match op.as_str() {
                "up" => Op::Up(arg as usize),
                "down" => Op::Down(arg as usize),
                "const" => Op::Const(arg),
                "add" => Op::Add,
                "mul" => Op::Mul,
                other => panic!("unknown op {other}"),
            }
        })
        .collect();

    let word_lookups = (0..labelled(tokens, &mut at, "word_lookups"))
        .map(|_| (number(tokens, &mut at) as usize, number(tokens, &mut at) as usize))
        .collect();

    let selected = (0..labelled(tokens, &mut at, "selected"))
        .map(|_| {
            let columns: Vec<usize> = (0..number(tokens, &mut at))
                .map(|_| number(tokens, &mut at) as usize)
                .collect();
            let values: Vec<u64> = (0..number(tokens, &mut at))
                .map(|_| number(tokens, &mut at) as u64)
                .collect();
            let selections = (0..number(tokens, &mut at))
                .map(|_| {
                    (0..number(tokens, &mut at))
                        .map(|_| (number(tokens, &mut at) as u32, number(tokens, &mut at) as u32))
                        .collect()
                })
                .collect();
            crate::runtime::Selected { columns, values, selections }
        })
        .collect();

    let permuted = (0..labelled(tokens, &mut at, "permuted"))
        .map(|_| {
            let columns: Vec<usize> = (0..number(tokens, &mut at))
                .map(|_| number(tokens, &mut at) as usize)
                .collect();
            let count = number(tokens, &mut at);
            let pairs = (0..count)
                .map(|_| (cells(tokens, &mut at), cells(tokens, &mut at)))
                .collect();
            crate::runtime::Permuted { columns, pairs }
        })
        .collect();

    let point_ties = (0..labelled(tokens, &mut at, "point_ties"))
        .map(|_| crate::runtime::Tie {
            column: number(tokens, &mut at) as usize,
            row: number(tokens, &mut at) as usize,
            target: crate::runtime::TieTarget::Broadcast(number(tokens, &mut at) as usize),
        })
        .collect();

    let reads = (0..labelled(tokens, &mut at, "reads"))
        .map(|_| {
            let value = number(tokens, &mut at) as usize;
            let bits =
                (0..number(tokens, &mut at)).map(|_| number(tokens, &mut at) as usize).collect();
            (value, bits, number(tokens, &mut at) as usize)
        })
        .collect();

    let cells = labelled(tokens, &mut at, "cells");
    assert_eq!(cells, num_cols, "the dump's cell columns disagree with num_cols");
    let rows = number(tokens, &mut at) as usize;
    let columns =
        (0..cells).map(|_| (0..rows).map(|_| number(tokens, &mut at)).collect()).collect();
    assert_eq!(at, tokens.len(), "the dump has {} trailing tokens", tokens.len() - at);

    Dumped {
        spec: Spec {
            num_cols,
            num_public,
            shifts,
            program,
            word_lookups,
            selected,
            permuted,
            point_ties,
            reads,
        },
        columns,
        num_vars,
    }
}

/// Compress `bytes` by piping them through `tool`, or `None` if it is absent.
fn squeezed(tool: &str, args: &[&str], bytes: &[u8]) -> Option<usize> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    child.stdin.take()?.write_all(bytes).ok()?;
    Some(child.wait_with_output().ok()?.stdout.len())
}

/// How far a real predicate's proof compresses, measured on its own bytes.
///
/// The test above proves `col0 + col1 = 0` over a wide, shallow trace. A
/// predicate the pipeline emits looks nothing like that: few rows, many
/// columns, word lookups, a pointer query. The two diverged when the backend
/// pin moved to 0.5.0, the real proofs growing about 40% while the synthetic
/// ones did not move, so a ratio taken off a synthetic proof stopped saying
/// anything about a real one.
///
/// An Ergo input's spending proof field tops out at 65535 bytes, so the
/// question is whether a real proof fits after deflate. `analysis/dump_uairs.exs`
/// writes the payloads; point `ZKFOL_UAIR_DIR` at where it wrote them and this
/// proves each one. With the variable unset there is nothing to measure and the
/// test says so rather than passing silently on nothing.
#[test]
fn how_far_a_real_proof_compresses() {
    const INPUT_PROOF_FIELD: usize = 65535;

    let Ok(dir) = std::env::var("ZKFOL_UAIR_DIR") else {
        println!("\nZKFOL_UAIR_DIR unset: no real UAIRs to measure\n");
        return;
    };

    let mut dumps: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("cannot read {dir}: {e}"))
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.extension().is_some_and(|e| e == "uair"))
        .collect();
    dumps.sort();
    assert!(!dumps.is_empty(), "no .uair dumps under {dir}");

    println!();
    println!(
        "{:>20} {:>5} {:>5} {:>5} {:>10} {:>10} {:>7} {:>10} {:>7}",
        "statement", "vars", "cols", "rows", "raw", "gzip -9", "ratio", "xz -9", "ratio"
    );
    for path in dumps {
        let text = std::fs::read_to_string(&path).expect("read dump");
        let dumped = parse_dump(&text);
        let (cols, rows) = (dumped.columns.len(), dumped.columns[0].len());
        LAST_PROOF.lock().unwrap().clear();

        proved(dumped.spec, Payload::I64(dumped.columns), dumped.num_vars, None)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let raw = LAST_PROOF.lock().unwrap().clone();
        assert!(!raw.is_empty(), "the macro did not capture the proof");

        let gz = squeezed("gzip", &["-9", "-c"], &raw).unwrap_or(0);
        let xz = squeezed("xz", &["-9", "-c"], &raw).unwrap_or(0);
        let name = path.file_stem().unwrap().to_string_lossy().to_string();
        println!(
            "{:>20} {:>5} {:>5} {:>5} {:>10} {:>10} {:>6.2}x {:>10} {:>6.2}x {}",
            name,
            dumped.num_vars,
            cols,
            rows,
            raw.len(),
            gz,
            raw.len() as f64 / gz.max(1) as f64,
            xz,
            raw.len() as f64 / xz.max(1) as f64,
            if gz <= INPUT_PROOF_FIELD { "fits deflated" } else { "OVER THE FIELD" }
        );
    }
    println!();
}
