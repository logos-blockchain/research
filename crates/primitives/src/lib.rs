//! Primitives of the post-quantum Logos circuits: the four hash suites
//! (Poseidon2 / RPO over Goldilocks / KoalaBear), the tagged sponge, the Jive
//! compression and the field encodings. Normative description:
//! `spec/pq-statements.md` §1–§2.

mod encode;
mod sponge;
mod suite;

pub use encode::{
    EncodeError, Limbs, bytes_to_elems, digest_lt, limb_layout, ticket_int, vrf_order,
};
pub use sponge::dst_tag;
pub use suite::{Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Suite};
