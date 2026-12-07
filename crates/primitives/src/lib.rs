//! Primitives of the post-quantum Logos circuits: the four hash suites
//! (Poseidon2 / RPO over Goldilocks / KoalaBear), the tagged sponge and the
//! Jive compression. Normative description: `spec/pq-statements.md` §1.

mod sponge;
mod suite;

pub use sponge::dst_tag;
pub use suite::{Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Suite};
