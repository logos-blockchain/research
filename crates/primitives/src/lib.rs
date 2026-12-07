//! Primitives of the post-quantum Logos circuits: the four hash suites
//! (Poseidon2 / RPO over Goldilocks / KoalaBear), the tagged sponge, the Jive
//! compression, the field encodings and the Merkle trees. Normative
//! description: `spec/pq-statements.md` §1–§3.

mod encode;
mod merkle;
mod sponge;
mod suite;

pub use encode::{
    EncodeError, Limbs, bytes_to_elems, digest_lt, limb_layout, ticket_int, vrf_order,
};
pub use merkle::{Imt, ImtError, MerklePath, SparseTree, imt_leaf, path_root};
pub use sponge::dst_tag;
pub use suite::{Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Suite};
