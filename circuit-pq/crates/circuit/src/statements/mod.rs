//! The statement circuits of spec §6–§8, written against the builder and the
//! gadgets: ZKTransfer ([`transfer`]), PoL ([`pol`]), PoQ ([`poq`]); the public-value and witness encodings
//! of each ([`encoding`]).
//!
//! The public values of a proof are, in this order (spec §2.6 O6, plan 2b
//! Global Constraints): the statement's public inputs in the order of §6.1 /
//! §7.1 / §8.1, then its outputs in the order of §6.3 / §7.3 / §8.3, each in
//! the encoding of §2.5. A byte input (`msg`, `k_part_*`) is a public value
//! in no constraint, bound only by the Fiat–Shamir transcript.
//!
//! The `prove_*` / `verify_*` functions and the `Prepared*` types here take
//! any configuration of [`crate::CircuitConfig`]: with [`crate::suite_config`]
//! they are the unbound plan 2b baseline (no §2.6 O6 binding; a byte input
//! enters only as its `bytes_to_elems` public values, which do not encode
//! its length). Prover A's zero-knowledge proofs of the three statements,
//! with the O6 binding (statement ID, suite, configuration, circuit digest,
//! each byte input length-prefixed at its fixed length), are
//! `pq_prover::statements` (`ZkTransfer`, `ZkPol`, `ZkPoq`), built on the
//! `*_instance` functions here.

pub mod encoding;
pub mod pol;
pub mod poq;
pub mod transfer;

/// The public values of an instance (inputs, then outputs) and its outputs.
pub type Instance<F, O> = (Vec<F>, O);

/// The components of the statement circuits: the first part of every gate
/// row's and hash call's label (`CircuitBuilder::scoped`), the categories
/// the trace maps color, in a fixed order shared by every statement and
/// suite (the order of the maps' categorical palette).
///
/// - `Merkle paths`: every path's levels, the set and IMT leaves they start
///   from, and the comparisons of their roots (ZKTransfer C3, PoL P1 / P3,
///   PoQ Q3's `registered`, Q4's `aged`).
/// - `note commitments`: `cm` of every note read or created, and the masked
///   output commitments `C_j`.
/// - `keys and nullifiers`: the key derivations, the nullifiers, their
///   masking, distinctness (C2) and non-membership (P4–P5, PoQ's
///   `unspent`), PoQ's selection randomness and key nullifier.
/// - `bits, flags and ranges`: activity flags, limb ranges and the slot
///   conditions on them (C1, C4), PoQ's role flags, mux and role check,
///   its slot window (Q1) and quota ranges (Q2).
/// - `lottery and ticket`: the ticket derivation, P0 (`t0`, `t1` below the
///   VRF order), the threshold and the winning comparison.
/// - `nonces`: ZKTransfer's nonce seed and output nonces, PoL's entropy
///   contribution and reward nonce.
/// - `balance`: ZKTransfer's C5 column equations and carries.
/// - `PoW`: PoQ's Q5 (the PoW ticket, the difficulty and the comparison).
pub const COMPONENTS: [&str; 8] = [
    component::MERKLE,
    component::COMMITMENTS,
    component::KEYS,
    component::RANGES,
    component::LOTTERY,
    component::NONCES,
    component::BALANCE,
    component::POW,
];

/// Component labels of the statement circuits: the one spelling of each,
/// [`COMPONENTS`] lists them.
pub(crate) mod component {
    pub(crate) const MERKLE: &str = "Merkle paths";
    pub(crate) const COMMITMENTS: &str = "note commitments";
    pub(crate) const KEYS: &str = "keys and nullifiers";
    pub(crate) const RANGES: &str = "bits, flags and ranges";
    pub(crate) const LOTTERY: &str = "lottery and ticket";
    pub(crate) const NONCES: &str = "nonces";
    pub(crate) const BALANCE: &str = "balance";
    pub(crate) const POW: &str = "PoW";
}
