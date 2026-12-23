//! Bytes nobody meant as a statement or a proof, given to a prover crate.
//!
//! What includes this is a test of its own, because the memory counted is the process's.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use rand::RngExt;
use zkfol_field::{Bound, Options, Proved, Prover, Refusal, Statement};

use super::support;

/// A prover crate, and how much it may take over a refusal.
#[derive(Clone, Copy)]
pub struct Asked {
    pub prover: Prover,
    pub prove: fn(&[u8], &[Vec<i64>], &Options) -> Proved,
    pub verify: fn(&[u8], &[u8]) -> Result<(), Refusal>,
    /// The statement whose honest bytes are changed, and in how many ways.
    pub honest: &'static str,
    pub changes: usize,
    /// How many bytes it may hold whatever it reads, and a hundred more for each it reads.
    pub room: usize,
    /// How many columns of eight bits it proves from the stack of a dirty scheduler of the BEAM,
    /// in public and, where it can hide them, in private.
    pub wide: &'static [(u32, bool)],
}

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

impl Asked {
    /// The refusal of `proof` for `statement`, held to a few seconds and to memory in proportion
    /// to what was read.
    fn refused(&self, name: &str, statement: &[u8], proof: &[u8]) -> Refusal {
        let before = HELD.load(Ordering::Relaxed);
        MOST.store(before, Ordering::Relaxed);
        let start = Instant::now();
        let said = (self.verify)(statement, proof).expect_err(name);
        let (time, held) = (start.elapsed(), MOST.load(Ordering::Relaxed) - before);
        assert!(time < Duration::from_secs(5), "{name}: {time:?}, {said}");
        let room = self.room + 100 * (statement.len() + proof.len());
        assert!(held < room, "{name}: {held} bytes, {said}");
        assert!(!matches!(said, Refusal::Stopped { .. }), "{name}: {said}");
        said
    }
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

/// Hold a crate to refusing all of it, from the stack that a dirty scheduler of the BEAM has.
pub fn refused_quickly_and_in_little_memory(asked: Asked) {
    let scheduler = std::thread::Builder::new().stack_size(320 << 10);
    scheduler.spawn(move || hostile_bytes(asked)).unwrap().join().unwrap();
}

fn hostile_bytes(asked: Asked) {
    let mut rng = rand::rng();
    let mut noise = |length: usize| (0..length).map(|_| rng.random()).collect::<Vec<u8>>();
    let refused = |name, statement: &[u8], proof: &[u8]| asked.refused(name, statement, proof);
    let honest = support::fixture(asked.honest);
    let field = asked.prover.fields()[0];
    let options = Options { field, ..Options::default() };
    let (statement, proof) = (asked.prove)(&honest.spec, honest.witness(), &options).unwrap();
    (asked.verify)(&statement, &proof).unwrap();

    // Noise, alone and behind an honest beginning.
    let shorter = statement.len().min(proof.len());
    for length in [0, 1, 13, 100, 10_000, 1_000_000] {
        refused("noise", &noise(length), &proof);
        refused("noise", &statement, &noise(length));
        for cut in [5, 9, 13, 41, 60, 300, 1000].into_iter().filter(|&cut| cut < shorter) {
            refused("noise", &[&statement[..cut], &noise(length)].concat(), &proof);
            refused("noise", &statement, &[&proof[..cut], &noise(length)].concat());
        }
    }
    // Honest bytes with a few words changed, to the ends of their range or to anything.
    for _ in 0..asked.changes {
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
        ("many wide columns", field.bits().min(62), 20 * n, 0, 4, 0, 0, vec![]),
        ("many Boolean columns", 1, n, 0, 4, 0, 0, vec![]),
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
            let statement = Statement::write(asked.prover, &options, &bounds, &spec);
            let said = refused(name, &statement, &proof);
            assert!(!matches!(said, Refusal::Rejected { .. }), "{name}: {said}");
        }
    }

    // Small statements that are dear to check, whether or not a prover has room for them: one
    // of many lookups, one with a multiset cell in each of its columns, one that reads each of
    // its columns at a computed index, and one that ties many rows.
    let claims = |n: u32| -> Vec<u8> {
        let pairs = (0..n / 2).flat_map(|k| words(&[1, 2 * k, 0, 1, 2 * k + 1, 0]));
        let columns: Vec<u32> = (0..n).collect();
        [words(&[n]), words(&columns), words(&[n / 2]), pairs.collect()].concat()
    };
    let reads = |n: u32| -> Vec<u8> {
        (0..n).flat_map(|k| words(&[6 + k, 6, 0, 1, 2, 3, 4, 5, 6 + k])).collect()
    };
    let ties = |n: u32| -> Vec<u8> {
        (0..n).flat_map(|row| [words(&[0, row]), vec![0], words(&[1])].concat()).collect()
    };
    let dear = [
        ("many lookups", 8, 4000, 4, 0, 0, vec![]),
        ("claims on some columns", 1, 500, 9, 4, 1, claims(500)),
        ("claims on many columns", 1, 2048, 12, 4, 1, claims(2048)),
        ("claims in a long trace", 1, 18, 13, 4, 1, claims(18)),
        ("reads of some columns", 1, 256, 6, 6, 250, reads(250)),
        ("reads of many columns", 1, 1030, 6, 6, 1024, reads(1024)),
        ("ties on some rows", 1, 2, 9, 5, 490, ties(490)),
        ("ties on many rows", 1, 2, 12, 5, 4000, ties(4000)),
        ("ties in a long trace", 1, 2, 13, 5, 18, ties(18)),
    ];
    for (name, bits, columns, num_vars, at, count, elements) in dear {
        let mut sections: [(u32, Vec<u8>); 7] = Default::default();
        sections[1] = (1, op(2, 0));
        sections[at] = (count, elements);
        let spec = spec(num_vars, columns, 0, sections);
        let bounds = vec![Bound::Bits(bits); columns as usize];
        refused(name, &Statement::write(asked.prover, &options, &bounds, &spec), &proof);
    }

    // A statement that is wide and honest is proved from the same stack.
    for &(columns, private) in asked.wide {
        let words = (0..columns).flat_map(|column| words(&[column, 8])).collect();
        let mut sections: [(u32, Vec<u8>); 7] = Default::default();
        sections[1] = (1, op(2, 0));
        sections[2] = (columns, words);
        let spec = spec(4, columns, 0, sections);
        let witness = vec![vec![0; 16]; columns as usize];
        let options = Options { private, ..options };
        let (statement, proof) = (asked.prove)(&spec, &witness, &options).unwrap();
        assert_eq!((asked.verify)(&statement, &proof), Ok(()), "{columns} columns");
    }
}
