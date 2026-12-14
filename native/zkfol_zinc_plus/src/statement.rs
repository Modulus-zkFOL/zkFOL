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

use std::panic::{catch_unwind, AssertUnwindSafe};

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

    // The public cells are uncounted: num_public and num_vars already say how many, and
    // they are every byte that is left. Held to that before anything is reserved, since a
    // short header can declare a cube no machine holds, and the allocation that fails for
    // it aborts the process rather than returning here.
    let rows = 1usize.checked_shl(u32::try_from(num_vars).ok()?)?;
    if num_public.checked_mul(rows)?.checked_mul(8)? != r.bytes.len() - r.at {
        return None;
    }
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
pub fn verify(statement: &[u8], proof: &[u8]) -> bool {
    catch_unwind(AssertUnwindSafe(|| verified(statement, proof))).unwrap_or(false)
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
/// # Safety
///
/// `statement` and `proof` must each point at `len` readable bytes, or be null.
#[no_mangle]
pub unsafe extern "C" fn zkfol_verify(
    statement: *const u8,
    statement_len: usize,
    proof: *const u8,
    proof_len: usize,
) -> i32 {
    if statement.is_null() || proof.is_null() {
        return 0;
    }

    let statement = std::slice::from_raw_parts(statement, statement_len);
    let proof = std::slice::from_raw_parts(proof, proof_len);
    i32::from(verify(statement, proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{run, Payload};

    /// A header that declares more public cells than the statement carries is refused
    /// before anything is reserved for them.
    ///
    /// The cells are the one part of a statement with no count of its own, so their size
    /// comes from the header alone, and forty-two bytes can declare a cube of 2^32 rows or
    /// four billion columns. Reserving that much fails, and a failed allocation aborts the
    /// process instead of panicking, so `verify`'s `catch_unwind` never sees it. Every case
    /// below took the test binary down before the check `[E]`.
    #[test]
    fn a_header_that_declares_cells_it_does_not_carry_reserves_nothing() {
        // The sections between the header and the cells, at this version.
        const SECTIONS: usize = 6;
        let statement = |num_vars: u32, num_public: u32, cells: usize| {
            let mut bytes = [MAGIC.as_slice(), &[VERSION]].concat();
            for n in [num_vars, num_public, num_public] {
                bytes.extend(n.to_be_bytes());
            }
            bytes.push(WIDTH_I64);
            bytes.extend(vec![0; 4 * SECTIONS + 8 * cells]);
            bytes
        };

        // The same shape carrying its cells is a statement, so the sections above are
        // this version's and the cases below reach the cells.
        assert!(parse(&statement(3, 1, 8)).is_some());

        for (num_vars, num_public) in [(31, 1), (32, 1), (32, 255), (1, u32::MAX)] {
            assert!(parse(&statement(num_vars, num_public, 0)).is_none());
        }
    }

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
    /// One observation this makes, and does not assert, because it is the backend's
    /// to change rather than this crate's `[E]`: not every byte of a statement moves
    /// the verdict. Altering the final byte is refused on every statement probed
    /// except the two `hop` ones, where that byte is a composed read's `result_row`.
    /// `hop`'s two reads share their bit rows and differ only in where the value is
    /// taken from and where the dereference lands; moving the second one's result row
    /// from 9 to 8, so both land together, still verifies against a proof made for
    /// the original. Every other alteration probed, a padded statement, a truncated
    /// one, and a changed shift amount, is caught.
    ///
    /// That is the argument for the node pinning the whole statement by digest rather
    /// than handing it to the verifier and trusting the verdict to notice a swap. It
    /// costs one hash and it does not depend on which fields the backend happens to
    /// bind this month.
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

            // Not every byte is verifier-visible; see the note on this module's test
            // for the one that is not. Printed rather than asserted, because which
            // fields bind is the backend's to say and this is only observing it.
            let mut last_byte = statement.clone();
            let last = last_byte.len() - 1;
            last_byte[last] ^= 1;

            println!(
                "{name:>24}  stmt {:>6}  proof {:>7}  final byte altered: {}",
                statement.len(),
                proof.len(),
                if verify(&last_byte, &proof) { "still verifies" } else { "refused" },
            );
        }
        println!();
    }
}
