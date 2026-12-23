//! How much proof a statement needs: FRI's parameters for the security asked for.
//!
//! Security here is proven security as `p3-security`, Plonky3's own calculator, counts it:
//! the better of the unique-decoding and the Johnson bound on every round of the protocol,
//! with a term each for the constraints, the out-of-domain point, the batched openings with
//! their 10 bits of proof of work, the low-degree test with its 16, the lookups, and
//! collisions of the hash. No conjecture about decoding past the Johnson bound enters. The
//! count does take the hash to be as good as its digest is long, and the sponge that draws
//! the challenges to be a random oracle.
//!
//! Prover and verifier both compute the parameters from the statement. Nothing in a proof
//! can lower them, and a statement can ask for no less than `LEAST_SECURITY`.

use p3_air::symbolic::{AirLayout, SymbolicExpressionExt};
use p3_batch_stark::num_batched_openings;
use p3_batch_stark::symbolic::{
    get_log_num_quotient_chunks, get_max_constraint_degree, get_symbolic_constraints,
};
use p3_field::{Algebra, BasedVectorSpace, Field, TwoAdicField};
use p3_lookup::{LogUpGadget, LookupProtocol, Lookups};
use p3_security::logup::{security_term, LogUpAir};
use p3_security::shape::{InstanceShape, StarkAirParams};
use p3_security::stark::proven_security_report;
use p3_security::LowDegreeTest;
use p3_uni_stark::{OpeningShape, Val};
use zkfol_field::{Refusal, Statement};

use crate::air::ZkfolAir;
use crate::config::{Fri, Suite};
use crate::layout::Layout;

/// The most columns committed. A Boolean one takes a byte to state and half a kilobyte to
/// check.
const MOST_COLUMNS: usize = 1 << 14;

/// The most periodic cells computed, 128 MiB of them and as much again to work on. A statement
/// asks for a whole column of them with a few bytes.
const MOST_PERIODIC: usize = 1 << 24;

/// The most lookup messages a row sends. Packing them takes time in their square, and their
/// sum is an expression that nests as deep as there are of them.
const MOST_MESSAGES: usize = 1 << 12;

/// The fewest rows committed. On fewer the bounds on the low-degree test say too little.
const LEAST_ROWS: usize = 8;

/// More queries than any level needs that the other terms let a statement reach.
const MOST_QUERIES: usize = 1 << 9;

/// The points a committed column is opened at: the challenge, and the row after it.
const POINTS: usize = 2;

/// What both sides hold before there is a proof.
pub struct Setup<S: Suite> {
    pub layout: Layout,
    pub fri: Fri,
    /// The lookups, those of one bus packed into shared columns where that costs no degree.
    pub lookups: Lookups<Val<S>>,
    /// More bytes than an honest proof takes.
    pub longest: usize,
}

impl<S: Suite> Setup<S>
where
    Val<S>: TwoAdicField,
    SymbolicExpressionExt<Val<S>, S::Challenge>: Algebra<S::Challenge>,
{
    /// The layout, lookups and parameters of `statement`, or why there are none that reach
    /// the security it asks for.
    pub fn new(statement: &Statement) -> Result<Self, Refusal> {
        let mut least = LEAST_ROWS;
        loop {
            let setup = Self::on(statement, least)?;
            // A blinded column hides its cells while it has more of them than a proof
            // reveals: two for every query and every coefficient of every opened value.
            // More rows can take another query, so this is asked again of the rows it adds.
            let revealed = 2 * (setup.fri.queries + S::Challenge::DIMENSION * POINTS);
            if S::BLINDS == 0 || setup.layout.height >= revealed {
                return Ok(setup);
            }
            least = revealed.next_power_of_two();
        }
    }

    fn on(statement: &Statement, least: usize) -> Result<Self, Refusal> {
        let limited = |what, size, limit| match size <= limit {
            true => Ok(()),
            false => Err(Refusal::TooLarge { what, size, limit }),
        };
        // A column of one byte in the statement is several in the layout.
        limited("columns", statement.spec.num_cols, MOST_COLUMNS)?;
        let layout = Layout::new(statement, least);
        let height = layout.height;
        limited("columns", layout.width, MOST_COLUMNS)?;
        limited("periodic cells", layout.periodic.len() * height, MOST_PERIODIC)?;
        limited("lookup messages", layout.messages(), MOST_MESSAGES)?;

        let hides = usize::from(S::BLINDS > 0);
        let air = ZkfolAir { spec: &statement.spec, layout: &layout };
        let widths = AirLayout::from_air::<Val<S>>(&air);
        let gadget = LogUpGadget::new();
        let lookups = Lookups::<Val<S>>::from_air::<S::Challenge, _>(&air)
            .map_err(|error| Refusal::Stopped { said: error.to_string() })?;
        let log_chunks = get_log_num_quotient_chunks::<Val<S>, S::Challenge, _, _>(
            &air, widths, height, &lookups, hides, &gadget,
        );
        let free = (1 << log_chunks) + 1 - hides;
        let lookups =
            lookups.pack_same_bus_with_degree(free, |lookup| gadget.constraint_degree(lookup));

        // The quotient is evaluated on the committed domain, which has to hold it.
        let log_blowup = log_chunks.max(1);
        let log_length = height.ilog2() as usize + hides;
        limited("doublings of the trace", log_length + log_blowup, Val::<S>::TWO_ADICITY)?;

        let (base, extension) = get_symbolic_constraints::<Val<S>, S::Challenge, _, _>(
            &air, widths, &lookups, &gadget,
        );
        let chunks = 1 << (log_chunks + hides);
        let constraints = StarkAirParams {
            num_constraints: base.len() + extension.len(),
            max_constraint_degree: get_max_constraint_degree::<Val<S>, S::Challenge, _, _>(
                &air, widths, height, &lookups, &gadget,
            ),
            num_quotient_chunks: chunks,
            max_combo: POINTS,
        };
        let openings = match S::BLINDS {
            0 => OpeningShape::new(),
            blinds => OpeningShape::hiding(blinds),
        };
        let shape = InstanceShape {
            log_trace_length: log_length,
            modulus_bits: S::Challenge::bits(),
            collision_resistance: S::COLLISION,
            num_batched_functions: num_batched_openings(
                layout.width,
                true,
                0,
                false,
                chunks,
                lookups.len(),
                S::Challenge::DIMENSION,
                openings,
            ),
        };
        let messages = LogUpAir {
            num_interactions: lookups.iter().map(|lookup| lookup.elements.len()).sum(),
            num_interactions_per_proof: 0,
            max_message_width: 2,
        };
        let bits = f64::from(statement.options.security) + S::SHORTFALL;
        let fri = |queries| Fri { log_blowup, queries }.parameters(());

        // The queries that reach the level by unique decoding. That bound is what decides
        // it here: the Johnson bound asks for fewer and loses more to the batched openings.
        let (mut few, mut enough) = (0, MOST_QUERIES);
        while enough - few > 1 {
            let queries = (few + enough) / 2;
            let tested = fri(queries).security_regime().proven_error_udr(&constraints, &shape);
            match tested.bits() < bits {
                true => few = queries,
                false => enough = queries,
            }
        }
        // More queries only make up for that one term. All of them have to reach the level.
        let sites = fri(enough).grinding_sites();
        let lookup = security_term(&messages, &shape, &sites);
        let regime = fri(enough).security_regime();
        let report =
            proven_security_report(&regime, &constraints, &shape, lookup.as_slice(), &sites);
        let reached = report.security_bits();
        if reached < bits {
            let bits = statement.options.security;
            let reached = (reached - S::SHORTFALL) as u8;
            return Err(Refusal::SecurityOutOfReach { bits, reached });
        }

        // Every column is opened twice, and every query opens a row of each matrix with its
        // path, in the four commitments and in the rounds of FRI, which are fewer than the
        // tree is deep. Elements take 8 bytes, challenges 16, digests 32.
        let depth = log_length + log_blowup;
        let query = 8 * shape.num_batched_functions + (4 + depth) * (32 * depth + 64);
        let longest = 1000 + 16 * shape.num_batched_functions + enough * query;
        Ok(Setup { fri: Fri { log_blowup, queries: enough }, lookups, layout, longest })
    }
}
