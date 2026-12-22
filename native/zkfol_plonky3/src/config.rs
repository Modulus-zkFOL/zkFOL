//! The cryptography of a proof: for each field its hash, commitments and challenges.
//!
//! Every suite commits with Poseidon2 Merkle trees, tests low degree with FRI, and draws its
//! challenges from a Poseidon2 sponge that has absorbed the statement's digest first. The
//! hiding suites salt every leaf and blind every committed column, with randomness the
//! caller seeds.

use p3_fri::FriParameters;
use rand::rngs::StdRng;

use p3_uni_stark::StarkGenericConfig;

/// The parameters of FRI that a statement decides; the others are constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fri {
    pub log_blowup: usize,
    pub queries: usize,
}

impl Fri {
    pub fn parameters<M>(self, mmcs: M) -> FriParameters<M> {
        FriParameters {
            log_blowup: self.log_blowup,
            log_final_poly_len: 0,
            max_log_arity: 2,
            num_queries: self.queries,
            // On a long trace over KoalaBear the batched openings run out of security first,
            // and more queries do nothing for them.
            batch_proof_of_work_bits: 10,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 16,
            mmcs,
        }
    }
}

/// One kind of proof: a field, and whether its commitments hide.
pub trait Suite: StarkGenericConfig {
    /// The bits by which the number of challenges falls short of a power of two, rounded up.
    const SHORTFALL: f64;
    /// The collision resistance of a commitment, in bits: half its digest, rounded down.
    const COLLISION: usize;
    /// The random columns a hiding commitment adds to every matrix.
    const BLINDS: usize;

    /// `digest` is the statement's. A verifier draws nothing from `rng`.
    fn new(fri: Fri, digest: &[u8; 32], rng: StdRng) -> Self;
}

macro_rules! suites {
    ($name:ident: $field:ty, extension $degree:literal, shortfall $shortfall:literal,
     collision $collision:literal,
     sponge $sponge:ty = $new_sponge:path, width $width:literal, rate $rate:literal,
     compression $compression:ty = $new_compression:path, width $two:literal,
     digest $digest:literal, salt $salt:literal) => {
        pub mod $name {
            use p3_challenger::{CanObserve, DuplexChallenger};
            use p3_commit::ExtensionMmcs;
            use p3_dft::Radix2DitParallel;
            use p3_field::extension::BinomialExtensionField;
            use p3_field::{Field, PrimeCharacteristicRing};
            use p3_fri::{HidingFriPcs, TwoAdicFriPcs};
            use p3_merkle_tree::{MerkleTreeHidingMmcs, MerkleTreeMmcs};
            use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
            use p3_uni_stark::StarkConfig;
            use rand::rngs::StdRng;
            use rand::SeedableRng;

            use super::{Fri, Suite};

            type Val = $field;
            type Packed = <Val as Field>::Packing;
            type Challenge = BinomialExtensionField<Val, $degree>;
            type Challenger = DuplexChallenger<Val, $sponge, $width, $rate>;
            type Dft = Radix2DitParallel<Val>;
            type Hash = PaddingFreeSponge<$sponge, $width, $rate, $digest>;
            type Compress = TruncatedPermutation<$compression, 2, $digest, $two>;

            type Mmcs = MerkleTreeMmcs<Packed, Packed, Hash, Compress, 2, $digest>;
            type Pcs = TwoAdicFriPcs<Val, Dft, Mmcs, ExtensionMmcs<Val, Challenge, Mmcs>>;
            pub type Plain = StarkConfig<Pcs, Challenge, Challenger>;

            type HidingMmcs =
                MerkleTreeHidingMmcs<Packed, Packed, Hash, Compress, StdRng, 2, $digest, $salt>;
            type HidingPcs = HidingFriPcs<
                Val,
                Dft,
                HidingMmcs,
                ExtensionMmcs<Val, Challenge, HidingMmcs>,
                StdRng,
            >;
            pub type Hiding = StarkConfig<HidingPcs, Challenge, Challenger>;

            impl Suite for Plain {
                const SHORTFALL: f64 = $shortfall;
                const COLLISION: usize = $collision;
                const BLINDS: usize = 0;

                fn new(fri: Fri, digest: &[u8; 32], _rng: StdRng) -> Self {
                    let mmcs =
                        Mmcs::new(Hash::new($new_sponge()), Compress::new($new_compression()), 0);
                    let fri = fri.parameters(ExtensionMmcs::new(mmcs.clone()));
                    StarkConfig::new(Pcs::new(Dft::default(), mmcs, fri), challenger(digest))
                }
            }

            impl Suite for Hiding {
                const SHORTFALL: f64 = Plain::SHORTFALL;
                const COLLISION: usize = Plain::COLLISION;
                const BLINDS: usize = $degree;

                fn new(fri: Fri, digest: &[u8; 32], mut rng: StdRng) -> Self {
                    let (hash, compress) =
                        (Hash::new($new_sponge()), Compress::new($new_compression()));
                    let mmcs = HidingMmcs::new(hash, compress, 0, StdRng::from_rng(&mut rng));
                    let fri = fri.parameters(ExtensionMmcs::new(mmcs.clone()));
                    let pcs = HidingPcs::new(Dft::default(), mmcs, fri, Self::BLINDS, rng);
                    StarkConfig::new(pcs, challenger(digest))
                }
            }

            /// A sponge that has absorbed `digest`, two bytes to an element.
            fn challenger(digest: &[u8; 32]) -> Challenger {
                let mut challenger = Challenger::new($new_sponge());
                let pairs =
                    digest.chunks_exact(2).map(|pair| u16::from_be_bytes([pair[0], pair[1]]));
                challenger.observe_slice(&pairs.map(Val::from_u16).collect::<Vec<_>>());
                challenger
            }
        }
    };
}

suites!(goldilocks: p3_goldilocks::Goldilocks, extension 2, shortfall 0.001, collision 127,
    sponge p3_goldilocks::Poseidon2Goldilocks<8>
        = p3_goldilocks::default_goldilocks_poseidon2_8, width 8, rate 4,
    compression p3_goldilocks::Poseidon2Goldilocks<8>
        = p3_goldilocks::default_goldilocks_poseidon2_8, width 8,
    digest 4, salt 2);

suites!(koala_bear: p3_koala_bear::KoalaBear, extension 4, shortfall 0.046, collision 123,
    sponge p3_koala_bear::Poseidon2KoalaBear<24>
        = p3_koala_bear::default_koalabear_poseidon2_24, width 24, rate 16,
    compression p3_koala_bear::Poseidon2KoalaBear<16>
        = p3_koala_bear::default_koalabear_poseidon2_16, width 16,
    digest 8, salt 4);
