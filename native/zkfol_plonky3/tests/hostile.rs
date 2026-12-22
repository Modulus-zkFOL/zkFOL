//! Bytes nobody meant as a statement or a proof: refused, quickly, and in little memory.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use rand::RngExt;
use zkfol_field::{Bound, Options, Prover, Refusal, Statement};
use zkfol_plonky3::{prove, verify};

#[path = "../../zkfol_field/tests/support/mod.rs"]
mod support;

struct Counting;

static HELD: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let held = HELD.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        MOST.fetch_max(held, Ordering::Relaxed);
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        HELD.fetch_sub(layout.size(), Ordering::Relaxed);
        System.dealloc(at, layout)
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The refusal of `proof` for `statement`, held to a few seconds and to memory in proportion
/// to what was read.
fn refused(name: &str, statement: &[u8], proof: &[u8]) -> Refusal {
    let before = HELD.load(Ordering::Relaxed);
    MOST.store(before, Ordering::Relaxed);
    let start = Instant::now();
    let said = verify(statement, proof).expect_err(name);
    let (time, held) = (start.elapsed(), MOST.load(Ordering::Relaxed) - before);
    assert!(time < Duration::from_secs(5), "{name}: {time:?}, {said}");
    assert!(
        held < (8 << 20) + 100 * (statement.len() + proof.len()),
        "{name}: {held} bytes, {said}"
    );
    assert!(!matches!(said, Refusal::Stopped { .. }), "{name}: {said}");
    said
}

/// A spec of these sections, each a count and its elements, its public cells all zero.
fn spec(num_vars: u32, columns: u32, public: u32, sections: [(u32, Vec<u8>); 7]) -> Vec<u8> {
    let header = words(&[num_vars, columns, public]);
    let mut bytes = [b"ZKFS\x02".as_slice(), &header, &[0]].concat();
    for (count, elements) in sections {
        bytes.extend(words(&[count]));
        bytes.extend(elements);
    }
    bytes.resize(bytes.len() + ((public as usize * 8) << num_vars), 0);
    bytes
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_be_bytes()).collect()
}

fn op(op: u8, arg: i64) -> Vec<u8> {
    [[op].as_slice(), &arg.to_be_bytes()].concat()
}

/// All of it in one test, because the counter is the process's, and called with the stack that
/// a dirty scheduler of the BEAM has.
#[test]
fn hostile_bytes_are_refused_quickly_and_in_little_memory() {
    let scheduler = std::thread::Builder::new().stack_size(320 << 10);
    scheduler.spawn(hostile_bytes).unwrap().join().unwrap();
}

fn hostile_bytes() {
    let mut rng = rand::rng();
    let mut noise = |length: usize| (0..length).map(|_| rng.random()).collect::<Vec<u8>>();
    let machine = support::fixture("regs_mod_1000");
    let options = Options::default();
    let (statement, proof) = prove(&machine.spec, machine.witness(), &options).unwrap();
    verify(&statement, &proof).unwrap();

    // Noise, alone and behind an honest beginning.
    for length in [0, 1, 13, 100, 10_000, 1_000_000] {
        refused("noise", &noise(length), &proof);
        refused("noise", &statement, &noise(length));
        for cut in [5, 9, 13, 41, 60, 300, 1000] {
            refused("noise", &[&statement[..cut], &noise(length)].concat(), &proof);
            refused("noise", &statement, &[&proof[..cut], &noise(length)].concat());
        }
    }
    // Honest bytes with a few words changed, to the ends of their range or to anything.
    for _ in 0..2000 {
        let mut words = noise(12).into_iter();
        let mut at = |length: usize| {
            u32::from_be_bytes([(); 4].map(|()| words.next().unwrap())) as usize % (length - 4)
        };
        let (one, other) = (at(statement.len()), at(proof.len()));
        let word =
            [[0; 4], [255; 4], [127, 255, 255, 255], [0, 0, 0, 1], noise(4).try_into().unwrap()]
                [at(9) % 5];
        let (mut changed, mut broken) = (statement.clone(), proof.clone());
        changed[one..one + 4].copy_from_slice(&word);
        broken[other..other + 4].copy_from_slice(&word);
        if changed != statement {
            refused("a changed statement", &changed, &proof);
        }
        if broken != proof {
            refused("a changed proof", &statement, &broken);
        }
    }

    // Statements that ask for far more than they say. Each has a name, the bound of its
    // columns, how many there are and how many are public, its rows as a power of two, and
    // one section of `n` or so elements where the others are trivial.
    let n = 50_000;
    let times = n as usize;
    let sum = [op(0, 0).repeat(times), op(3, 0).repeat(times - 1)].concat();
    let shifts: Vec<u8> = (0..n).flat_map(|k| words(&[0, 2 + k])).collect();
    let group = [words(&[1, 0, n]), vec![0; 8 * times]].concat();
    let cells = [group.clone(), words(&[1, n]), words(&[0, 1]).repeat(times)].concat();
    let empty = [group, words(&[n]), words(&[0]).repeat(times)].concat();
    let ties = (0..n).flat_map(|k| [words(&[0, k]), vec![0], words(&[1])].concat()).collect();
    let reads = words(&[0, 1, 1, 2]).repeat(times);
    let roots = op(0, 0).repeat(4 * times);
    let large = [
        ("many columns", 8, n, 0, 4, 0, 0, vec![]),
        ("many wide columns", 62, 20 * n, 0, 4, 0, 0, vec![]),
        ("many Boolean columns", 1, n, 0, 4, 0, 0, vec![]),
        ("many lookup messages", 8, 4000, 0, 4, 0, 0, vec![]),
        ("many rows", 1, 1, 0, 20, 0, 0, vec![]),
        ("many long shifts", 8, 1, 0, 20, 0, n, shifts),
        ("a deep constraint", 1, 1, 0, 4, 1, 2 * n - 1, sum),
        ("a public column read often", 0, 1, 1, 17, 1, 4 * n, roots),
        ("a cell selected many times", 8, 1, 0, 4, 3, 1, cells),
        ("many selections of many values", 8, 1, 0, 4, 3, 1, empty),
        ("many ties", 8, 2, 0, 20, 5, n, ties),
        ("many reads", 1, 3, 0, 1, 6, n, reads),
    ];
    for (name, bits, columns, public, num_vars, at, count, elements) in large {
        let mut sections: [(u32, Vec<u8>); 7] = Default::default();
        sections[1] = (1, op(0, 0));
        sections[at] = (count, elements);
        let spec = spec(num_vars, columns, public, sections);
        // Zero bits is how a public column's bound is written.
        let bounds = vec![Bound::Bits(bits); columns as usize];
        for private in [false, true] {
            let options = Options { private, ..options };
            let statement = Statement::write(Prover::Plonky3, &options, &bounds, &spec);
            let said = refused(name, &statement, &proof);
            assert!(!matches!(said, Refusal::Rejected { .. }), "{name}: {said}");
        }
    }

    // A statement that is wide and honest is proved from the same stack.
    for (columns, private) in [(600, false), (300, true)] {
        let words = (0..columns).flat_map(|column| words(&[column, 8])).collect();
        let mut sections: [(u32, Vec<u8>); 7] = Default::default();
        sections[1] = (1, op(2, 0));
        sections[2] = (columns, words);
        let spec = spec(4, columns, 0, sections);
        let witness = vec![vec![0; 16]; columns as usize];
        let options = Options { private, ..options };
        let (statement, proof) = prove(&spec, &witness, &options).unwrap();
        assert_eq!(verify(&statement, &proof), Ok(()), "{columns} columns");
    }
}
