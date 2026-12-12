//! The randomizer polynomial (spec §12.6, HAK Protocol 2 step 1 and
//! Lemma 2): `R_EF = Σ_i e_i·R_i`, `R_0, …, R_{k−1}` uniform in `F[X]_{<T}`,
//! committed in round 1 as `k` base columns and added, with coefficient 1,
//! to the DEEP polynomial. It is a genuine extension-field polynomial
//! (not `k` copies of one base polynomial batched with powers of a
//! challenge): its coordinates are independent uniform polynomials.

use p3_field::{ExtensionField, TwoAdicField};
use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::field::combine_basis;
use crate::zk::rng;
use crate::{Mat, ntt};

/// The values of `R_0, …, R_{k−1}` on `H′` (`t` points, natural order),
/// drawn point by point, each point its `k` columns in order (spec §12.6):
/// uniform values on `H′` are a uniform polynomial of degree `< t`.
pub fn draw<S: Suite>(rng: &mut ProofRng<S>, t: usize, k: usize) -> Mat<S::F> {
    rng::matrix(rng, t, k)
}

/// The randomizer's columns on the LDE coset `shift · ⟨ω⟩` of
/// `t · 2^log_blowup` points (bit-reversed rows), from its values on `H′`.
pub fn lde<F: TwoAdicField + Ord>(values: Mat<F>, log_blowup: usize, shift: F) -> Mat<F> {
    ntt::lde_batch(values, log_blowup, shift)
}

/// `R_EF` at a point, from its `k` base columns' values there.
pub fn value<F: TwoAdicField, EF: ExtensionField<F>>(coords: &[F]) -> EF {
    combine_basis(coords)
}
