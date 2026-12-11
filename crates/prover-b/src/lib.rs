//! Prover B of the PQ Logos circuits: our own hash-based STARK over the
//! `pq-circuit` AIRs (spec §12). From Plonky3 it takes only the fields, the
//! permutations, the FFTs and the matrices, the AIR builder traits and the
//! symbolic interaction types (`tests/deps.rs` enforces it); everything from
//! the arithmetization to Fiat–Shamir is its own.
//!
//! - [`field`]: the four permitted extensions ([`BExt`]: GL³, GL⁵, KB⁵,
//!   KB⁸), the configuration-time check [`field::permitted`] and
//!   [`field::combine_basis`].
//! - [`mat`]: the matrix type [`Mat`] (Plonky3's row-major matrix).
//! - [`domain`]: the evaluation domains, multiplicative cosets [`Coset`]
//!   with their vanishing polynomial and boundary selectors.
//! - [`ntt`]: interpolation and coset evaluation over `p3-dft`, evaluations in
//!   bit-reversed row order (spec §12.3).
//! - [`ConfigError`]: a configuration B refuses.

#![forbid(unsafe_code)]

pub mod domain;
mod error;
pub mod field;
pub mod mat;
pub mod ntt;

pub use domain::Coset;
pub use error::ConfigError;
pub use field::BExt;
pub use mat::Mat;
