//! Prover B of the PQ Logos circuits: our own hash-based STARK over the
//! `pq-circuit` AIRs (spec §12). From Plonky3 it takes only the fields, the
//! permutations, the FFTs and the matrices, the AIR builder traits and the
//! symbolic interaction types (`tests/deps.rs` enforces it); everything from
//! the arithmetization to Fiat–Shamir is its own.
//!
//! - [`arith`]: the arithmetization — the AIR compiled into B's constraint
//!   program ([`arith::Program`]), B's LogUp ([`arith::logup`]) and the
//!   quotient's numerator ([`arith::quotient`]).
//! - [`field`]: the four permitted extensions ([`BExt`]: GL³, GL⁵, KB⁵,
//!   KB⁸), the configuration-time check [`field::permitted`] and
//!   [`field::combine_basis`].
//! - [`mat`]: the matrix type [`Mat`] (Plonky3's row-major matrix).
//! - [`domain`]: the evaluation domains, multiplicative cosets [`Coset`]
//!   with their vanishing polynomial and boundary selectors.
//! - [`ntt`]: interpolation and coset evaluation over `p3-dft`, evaluations in
//!   bit-reversed row order (spec §12.3).
//! - [`transcript`]: the Fiat–Shamir transcript [`Transcript`] (the §1.5
//!   duplex), query indices and grinding.
//! - [`binding`](mod@binding): the transcript binding of spec §12.2
//!   ([`binding()`], [`BConfig`]).
//! - [`merkle`]: salted Merkle commitments with caps and pruned
//!   multi-openings (spec §12.3).
//! - [`encode`]: the canonical proof encoding of spec §12.4 ([`encode::Writer`],
//!   [`encode::Reader`]).
//! - [`zk`]: the zero-knowledge machinery of spec §12.6 (after
//!   Haböck–Al Kindi, ePrint 2024/1037): the leakage budget, the masks, the
//!   randomizer, an attempt's generators and the restart rule.
//! - [`iopp`]: the low-degree test of the DEEP polynomial, one [`Iopp`] per
//!   candidate: [`Fri`] (spec §12.7).
//! - [`stark`]: the STARK layer ([`Prepared`]: configuration checks, the
//!   prover with its restart loop, the verifier).
//! - [`statements`]: zero-knowledge proofs of the three statements
//!   ([`BTransfer`], [`BPol`], [`BPoq`]), FRI by default.
//! - [`shape`]: a proof's shape ([`ProofShape`]), for the calculators.
//! - [`ConfigError`]: a configuration B refuses.

#![forbid(unsafe_code)]

pub mod arith;
pub mod binding;
pub mod domain;
pub mod encode;
mod error;
pub mod field;
pub mod iopp;
pub mod mat;
pub mod merkle;
pub mod ntt;
pub mod shape;
pub mod stark;
pub mod statements;
pub mod transcript;
pub mod zk;

pub use binding::{BConfig, Batching, Candidate, binding};
pub use domain::Coset;
pub use error::ConfigError;
pub use field::BExt;
pub use iopp::Iopp;
pub use iopp::fri::{Fri, FriParams};
pub use mat::Mat;
pub use shape::ProofShape;
pub use stark::{BParams, PowSites, Prepared, ProveError, VerifyError};
pub use statements::{BPol, BPoq, BTransfer, StatementProveError, StatementVerifyError};
pub use transcript::Transcript;
