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
