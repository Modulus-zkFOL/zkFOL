//! Verifying a statement without proving it, and the wire form that carries one.
//!
//! Proving and verifying arrive together in `lib.rs` because the prover has the
//! trace in hand. A node has neither the trace nor the witness: it has the bytes
//! a spend carried and the box those bytes must answer to. So this reads a
//! statement written by `Zkfol.Uair.Wire`, rebuilds the public trace and the
//! protocol parameters from it, and asks the verifier alone.
//!
//! Rebuilding the parameters is what makes that possible. `setup_pp` derives the
//! code and the commitment shape from `num_vars`, the column count and the row
//! length, with no randomness anywhere, so a verifier holding the statement holds
//! everything the prover set up from. Nothing about the parameters travels.
//!
//! Every entry point here is total. A statement that does not parse, a proof that
//! does not read back, and a panic anywhere inside the backend all come out as
//! `false`, because a node cannot afford to distinguish "invalid" from "broken" on
//! the consensus path and must never be induced to abort by a spend it was handed.

use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Once;

use crypto_primitives::PrimeField;
use zinc_protocol::ZincPlusPiop;
use zinc_transcript::traits::GenTranscribable;
use zinc_uair::{ideal::DegreeOneIdeal, ideal_collector::IdealOrZero, Uair};

use crate::config::{setup_pp, Cfg, D, F, PERFORM_CHECKS};
use crate::runtime::{self, Op, RuntimeUair, Selected, Spec, Tie, TieTarget, SPEC};

/// `ZKFS`, the first four bytes of every statement.
const MAGIC: &[u8; 4] = b"ZKFS";

/// The only statement version this reads.
const VERSION: u8 = 1;

/// The only cell width version 1 writes.
const WIDTH_I64: u8 = 0;

/// A statement as the wire carries it: the spec, the cube's width, and the public
/// columns whole. The witness is absent, which is the point of it.
pub struct Statement {
    pub spec: Spec,
    pub num_vars: usize,
    pub public: Vec<Vec<i64>>,
}

/// A cursor over the statement bytes. Every read is fallible and none can run off
/// the end, so a truncated or hostile statement is a `None` rather than a panic.
struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Reader { bytes, at: 0 }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_be_bytes(self.take(4)?.try_into().ok()?))
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_be_bytes(self.take(8)?.try_into().ok()?))
    }

    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_be_bytes(self.take(8)?.try_into().ok()?))
    }

    fn usize(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    /// A count, held under what the remaining bytes could possibly hold, so a
    /// declared four billion elements allocates nothing.
    fn count(&mut self) -> Option<usize> {
        let n = self.usize()?;
        (n <= self.bytes.len() - self.at + 1).then_some(n)
    }

    fn done(&self) -> bool {
        self.at == self.bytes.len()
    }
}

/// Read a statement, or `None` if these bytes are not one. Total.
pub fn parse(bytes: &[u8]) -> Option<Statement> {
    let mut r = Reader::new(bytes);

    if r.take(4)? != MAGIC || r.u8()? != VERSION {
        return None;
    }

    let num_vars = r.usize()?;
    let num_cols = r.usize()?;
    let num_public = r.usize()?;

    if r.u8()? != WIDTH_I64 || num_public > num_cols || num_vars == 0 || num_vars > 32 {
        return None;
    }

    let mut shifts = Vec::new();
    for _ in 0..r.count()? {
        shifts.push((r.usize()?, r.usize()?));
    }

    let mut program = Vec::new();
    for _ in 0..r.count()? {
        let op = r.u8()?;
        let arg = r.i64()?;
        program.push(match op {
            0 => Op::Up(usize::try_from(arg).ok()?),
            1 => Op::Down(usize::try_from(arg).ok()?),
            2 => Op::Const(arg),
            3 => Op::Add,
            4 => Op::Mul,
            _ => return None,
        });
    }

    let mut word_lookups = Vec::new();
    for _ in 0..r.count()? {
        word_lookups.push((r.usize()?, r.usize()?, r.usize()?));
    }

    let mut selected = Vec::new();
    for _ in 0..r.count()? {
        let mut columns = Vec::new();
        for _ in 0..r.count()? {
            columns.push(r.usize()?);
        }
        let mut values = Vec::new();
        for _ in 0..r.count()? {
            values.push(r.u64()?);
        }
        let mut selections = Vec::new();
        for _ in 0..r.count()? {
            let mut cells = Vec::new();
            for _ in 0..r.count()? {
                cells.push((r.u32()?, r.u32()?));
            }
            selections.push(cells);
        }
        selected.push(Selected { columns, values, selections });
    }

    let mut point_ties = Vec::new();
    for _ in 0..r.count()? {
        let column = r.usize()?;
        let row = r.usize()?;
        if r.u8()? != 0 {
            return None;
        }
        point_ties.push(Tie { column, row, target: TieTarget::Broadcast(r.usize()?) });
    }

    let mut reads = Vec::new();
    for _ in 0..r.count()? {
        let value = r.usize()?;
        let mut bits = Vec::new();
        for _ in 0..r.count()? {
            bits.push(r.usize()?);
        }
        reads.push((value, bits, r.usize()?));
    }

    // The public cells are uncounted: num_public and num_vars already say how many.
    let rows = 1usize.checked_shl(u32::try_from(num_vars).ok()?)?;
    let mut public = Vec::with_capacity(num_public);
    for _ in 0..num_public {
        let mut column = Vec::with_capacity(rows);
        for _ in 0..rows {
            column.push(r.i64()?);
        }
        public.push(column);
    }

    // Trailing bytes mean this is not the statement it claims to be. Refusing them
    // keeps the encoding canonical: one statement, one byte string, one digest.
    r.done().then_some(Statement {
        spec: Spec {
            num_cols,
            num_public,
            shifts,
            program,
            word_lookups,
            selected,
            point_ties,
            reads,
        },
        num_vars,
        public,
    })
}

/// Whether `proof` establishes `statement`. Total: never panics, never hangs on a
/// timer, and answers `false` for anything it cannot read.
///
/// One verification at a time in a process, because the spec a run reads is a
/// global; see [`runtime::WRITING`]. Verification is 1.5ms to 40ms, so a node
/// that serialises it still clears a block's worth inside a block, and a wrong
/// verdict from a race costs more than the parallelism is worth.
pub fn verify(statement: &[u8], proof: &[u8]) -> bool {
    let _writing = runtime::WRITING
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    hush();
    QUIET.with(|quiet| quiet.set(true));
    let verdict = catch_unwind(AssertUnwindSafe(|| verified(statement, proof))).unwrap_or(false);
    QUIET.with(|quiet| quiet.set(false));
    verdict
}

thread_local! {
    /// Set while this thread is inside [`verify`], where a panic is a verdict and
    /// not a fault.
    static QUIET: Cell<bool> = const { Cell::new(false) };
}

/// Stop panics raised inside [`verify`] from reaching the log, once, and leave
/// every other panic printing as it did.
///
/// A malformed proof panics inside the backend rather than returning an error,
/// which [`verify`] already answers `false` to. What it did not do is stop the
/// message: a spender chooses the bytes, so a spender chooses how much a node
/// writes to disk, and at a hundred refusals a block that is hundreds of
/// megabytes a day of stack traces about transactions that were refused. The
/// prover's panics still print, because they are faults and nobody outside
/// chooses them.
fn hush() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let printing = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !QUIET.with(|quiet| quiet.get()) {
                printing(info);
            }
        }));
    });
}

fn verified(statement: &[u8], proof: &[u8]) -> bool {
    let Some(stmt) = parse(statement) else {
        return false;
    };

    if stmt.public.len() != stmt.spec.num_public {
        return false;
    }

    let (num_vars, num_cols) = (stmt.num_vars, stmt.spec.num_cols);
    *SPEC.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = Some(stmt.spec);

    let Ok(pp) = setup_pp(num_vars, num_cols, None) else {
        return false;
    };

    let proof = zinc_protocol::Proof::<F>::read_transcription_bytes_exact(proof);
    let public_trace = runtime::trace(stmt.public, num_vars);

    let proj_ideal = |ideal: &IdealOrZero<<RuntimeUair<i64> as Uair>::Ideal>,
                      field_cfg: &<F as PrimeField>::Config| {
        ideal.map(|i| DegreeOneIdeal::from_with_cfg(i, field_cfg))
    };

    ZincPlusPiop::<Cfg, RuntimeUair<i64>, F, D>::verify::<_, PERFORM_CHECKS>(
        &pp,
        proof,
        &public_trace,
        num_vars,
        zinc_protocol::project_scalar_fn,
        proj_ideal,
    )
    .is_ok()
}

/// The C entry point a JVM binds: `1` when the proof establishes the statement,
/// `0` otherwise.
///
/// A plain C ABI rather than a JNI signature, so it binds from JNA without a shim
/// and from JNI with a three line one, and so it is callable from anything else
/// that can dial a shared object. `docs/verifier-boundary.md` section 2 has the
/// reasoning for the boundary; this is the surface that reasoning was about.
///
/// Neither buffer is retained past the call and neither is written to. `0` is the
/// answer to a null pointer as well as to a bad proof, because a node's only
/// useful response to either is to refuse the spend.
///
/// The lengths are `u64` rather than `usize` so the JVM side can declare them
/// `long` and be right on every platform, instead of guessing at the width of a
/// `size_t` it cannot see.
///
/// # Safety
///
/// `statement` and `proof` must each point at `len` readable bytes, or be null.
#[no_mangle]
pub unsafe extern "C" fn zkfol_verify(
    statement: *const u8,
    statement_len: u64,
    proof: *const u8,
    proof_len: u64,
) -> i32 {
    let (Ok(statement_len), Ok(proof_len)) =
        (usize::try_from(statement_len), usize::try_from(proof_len))
    else {
        return 0;
    };

    if statement.is_null() || proof.is_null() {
        return 0;
    }

    let statement = std::slice::from_raw_parts(statement, statement_len);
    let proof = std::slice::from_raw_parts(proof, proof_len);
    i32::from(verify(statement, proof))
}

/// The identity of the rules this library applies, as a NUL-terminated string
/// that lives for the life of the process and must not be freed by the caller.
///
/// A verdict here is decided by two things and no others: the statement format
/// this reads, and the backend it verifies against. So the id names both. Two
/// builds of the same source answer every triple identically and share an id; a
/// moved zinc pin does not, which is what
/// `ChainSettings.predicateVerifierId` needs in order to turn a node running the
/// wrong verifier into a loud refusal rather than a quiet chain split.
#[no_mangle]
pub extern "C" fn zkfol_verifier_id() -> *const std::os::raw::c_char {
    static ID: std::sync::OnceLock<std::ffi::CString> = std::sync::OnceLock::new();

    ID.get_or_init(|| {
        std::ffi::CString::new(format!("zkfol-statement-v{VERSION}/{}", crate::BACKEND))
            .expect("the id has no interior nul")
    })
    .as_ptr()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{run, Payload};

    /// A real proof answered from the wire statement alone.
    ///
    /// Everything else here proves and verifies in one call, holding the trace
    /// between them, which is the one thing a node cannot do. This proves from the
    /// dumped payload and then throws it away, keeping only what a spend carries:
    /// the statement bytes and the proof bytes. If the two sides of the encoding
    /// ever disagree, this is where it shows, because the verifier is rebuilding
    /// the spec, the public trace and the protocol parameters from the bytes rather
    /// than being handed the prover's.
    ///
    /// Point `ZKFOL_UAIR_DIR` at the output of `analysis/dump_uairs.exs`, which
    /// writes each emission as both a payload and a statement.
    ///
    /// The last byte is probed across a range of values rather than flipped once,
    /// and the reason is a correction worth keeping `[E]`. Flipped once, `hop`'s
    /// final byte, a composed read's `result_row`, moved from 9 to 8 and the proof
    /// still verified, which read like a field the verifier does not bind. It is
    /// not. `hop`'s trace has six all-ones columns, rows 8 and 9 among them, so the
    /// altered statement claims the dereference lands on a row holding exactly the
    /// same cells, which is true, and accepting it is correct.
    ///
    /// Swept 0 to 11 the pattern is unambiguous: `hop` accepts 1, 2, 4, 8, 9 and 11,
    /// which are precisely its all-ones columns, and refuses 0, 3, 5, 6, 7 and 10,
    /// which hold `[16,1,..]`, `[15,0,..]`, zeros and `[2,1,..]`. Every other
    /// statement here accepts exactly its own value and refuses all eleven others.
    /// The field is bound, and one data point was not evidence.
    ///
    /// The node still pins the whole statement by digest, and that is unaffected: it
    /// costs one hash, and it does not depend on reasoning correctly about which
    /// fields a backend binds, which is a thing this test got wrong once already.
    #[test]
    fn a_real_statement_verifies_from_its_wire_form() {
        let Ok(dir) = std::env::var("ZKFOL_UAIR_DIR") else {
            println!("\nZKFOL_UAIR_DIR unset: no real statements to verify\n");
            return;
        };

        let mut dumps: Vec<_> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("cannot read {dir}: {e}"))
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| path.extension().is_some_and(|e| e == "uair"))
            .filter(|path| path.with_extension("stmt").exists())
            .collect();
        dumps.sort();
        assert!(!dumps.is_empty(), "no .uair/.stmt pairs under {dir}");

        println!();
        for path in dumps {
            let name = path.file_stem().unwrap().to_string_lossy().to_string();
            let dumped = crate::measure::parse_dump(&std::fs::read_to_string(&path).unwrap());
            let statement = std::fs::read(path.with_extension("stmt")).unwrap();

            // Prove, then keep only what a spend would carry.
            let num_public = dumped.spec.num_public;
            *SPEC.lock().unwrap() = Some(dumped.spec);
            crate::measure::LAST_PROOF.lock().unwrap().clear();
            run(Payload::I64(dumped.columns), dumped.num_vars, num_public, None)
                .unwrap_or_else(|e| panic!("{name}: {e}"));
            let proof = crate::measure::LAST_PROOF.lock().unwrap().clone();
            assert!(!proof.is_empty(), "{name}: the macro did not capture the proof");

            // The statement parses to what the prover was given.
            let parsed = parse(&statement).unwrap_or_else(|| panic!("{name}: statement unread"));
            assert_eq!(parsed.num_vars, dumped.num_vars, "{name}: num_vars");
            assert_eq!(parsed.public.len(), num_public, "{name}: public columns");

            assert!(verify(&statement, &proof), "{name}: a real proof was refused");

            // A proof for another statement is not this statement's proof, and a
            // statement altered anywhere is not the one that was proved.
            let mut other_proof = proof.clone();
            other_proof[0] ^= 1;
            assert!(!verify(&statement, &other_proof), "{name}: a mangled proof passed");

            assert!(!verify(&statement, &[]), "{name}: an empty proof passed");
            assert!(!verify(&[], &proof), "{name}: an empty statement passed");

            // A trailing byte and a truncation are both refused, which is what keeps
            // the encoding canonical: one statement, one byte string, one digest.
            let mut trailing = statement.clone();
            trailing.push(0);
            assert!(!verify(&trailing, &proof), "{name}: a padded statement passed");
            assert!(
                !verify(&statement[..statement.len() - 1], &proof),
                "{name}: a truncated statement passed"
            );

            // The shift list is verifier-visible: altering one amount is caught.
            // Offset 29 is the low byte of the first shift's amount, after the five
            // byte header, three counts, the width tag, the shift count and one column.
            if !parsed.spec.shifts.is_empty() {
                let mut shifted = statement.clone();
                shifted[29] ^= 1;
                assert!(!verify(&shifted, &proof), "{name}: an altered shift passed");
            }

            // Beside the statement, so the JVM side can be handed a real pair without
            // a quarter megabyte of hex being checked into the node repository.
            std::fs::write(path.with_extension("proof"), &proof).unwrap();

            // The final byte across a range of values rather than one flip. One flip
            // is not evidence: a row whose cells happen to equal its neighbour's makes
            // the altered statement true as well, and the verifier is right to accept
            // it. See the note on this test.
            let last = statement.len() - 1;
            let outcomes: Vec<String> = (0u8..12)
                .map(|to| {
                    let mut altered = statement.clone();
                    altered[last] = to;
                    format!("{to}{}", if verify(&altered, &proof) { "Y" } else { "n" })
                })
                .collect();

            println!(
                "{name:>24}  stmt {:>6}  proof {:>7}  last byte: {}",
                statement.len(),
                proof.len(),
                outcomes.join(" "),
            );
        }
        println!();
    }

    /// Two statements verified at once, from many threads, still answer about
    /// themselves.
    ///
    /// The spec a run reads is a process global, so a verifier that did not
    /// serialise would have one thread write its spec, the other overwrite it, and
    /// the first then verify its proof against the second's statement and refuse a
    /// proof that is good. A node reaching a verdict by thread timing is two nodes
    /// disagreeing about one block, which is why this asserts every verdict and not
    /// a rate.
    ///
    /// It needs two statements whose specs differ, so it reuses the dumps of the
    /// test above; without `ZKFOL_UAIR_DIR` there is nothing to cross.
    #[test]
    fn two_statements_verified_at_once_do_not_cross() {
        let Ok(dir) = std::env::var("ZKFOL_UAIR_DIR") else {
            println!("\nZKFOL_UAIR_DIR unset: no real statements to cross\n");
            return;
        };

        let mut dumps: Vec<_> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("cannot read {dir}: {e}"))
            .filter_map(|entry| entry.ok().map(|e| e.path()))
            .filter(|path| path.extension().is_some_and(|e| e == "uair"))
            .filter(|path| path.with_extension("stmt").exists())
            .collect();
        dumps.sort();
        assert!(dumps.len() >= 2, "need two .uair/.stmt pairs under {dir}");

        // Prove both first, one at a time, because proving writes the spec too.
        let pairs: Vec<(String, Vec<u8>, Vec<u8>)> = dumps[..2]
            .iter()
            .map(|path| {
                let name = path.file_stem().unwrap().to_string_lossy().to_string();
                let dumped = crate::measure::parse_dump(&std::fs::read_to_string(path).unwrap());
                let statement = std::fs::read(path.with_extension("stmt")).unwrap();
                let num_public = dumped.spec.num_public;
                *SPEC.lock().unwrap() = Some(dumped.spec);
                crate::measure::LAST_PROOF.lock().unwrap().clear();
                run(Payload::I64(dumped.columns), dumped.num_vars, num_public, None)
                    .unwrap_or_else(|e| panic!("{name}: {e}"));
                let proof = crate::measure::LAST_PROOF.lock().unwrap().clone();
                (name, statement, proof)
            })
            .collect();

        let rounds = 8;
        let crossed: Vec<String> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4)
                .map(|worker| {
                    let (name, statement, proof) = &pairs[worker % 2];
                    scope.spawn(move || {
                        (0..rounds)
                            .filter(|_| !verify(statement, proof))
                            .map(|round| format!("{name} round {round}"))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });

        assert!(
            crossed.is_empty(),
            "a good proof was refused while another statement verified: {crossed:?}"
        );
        println!(
            "\n{} and {}: 4 threads x {rounds} rounds, no crossing\n",
            pairs[0].0, pairs[1].0
        );
    }
}
