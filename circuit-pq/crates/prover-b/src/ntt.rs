//! Interpolation and coset evaluation of matrix columns: thin wrappers over
//! `p3-dft`'s `Radix2DitParallel` (`p3-dft` for FFTs only; the one file of B
//! that uses `p3-dft`, `tests/deps.rs`).
//!
//! Conventions, fixed here for all of B:
//!
//! - evaluations given to B (the trace) are on the subgroup `H` of the
//!   matrix height, in natural row order; coefficients are in natural order
//!   (row `i` the coefficient of `x^i`);
//! - evaluations B computes on a coset `shift · H'` (`|H'|` the height times
//!   the blowup) are in **bit-reversed** row order: row `r` holds the value
//!   at `shift · ω'^{rev(r)}`, `rev` the reversal of `log2 |H'|` bits. A FRI
//!   fold coset, and the coset leaf of spec §12.3, is then a run of
//!   consecutive rows: with `N = 2^m` rows and `a = 2^s` rows per leaf,
//!   §12.3's (natural-order) leaf `j` is stored chunk `rev_{m−s}(j)`, and
//!   single-row leaf `i` is stored row `rev_m(i)` ([`crate::merkle`]);
//! - the LDE shift is [`default_shift`] (`F::GENERATOR`) unless the caller
//!   passes another.
//!
//! Every function is deterministic: one thread or many give the same bits.

use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::TwoAdicField;
use p3_matrix::Matrix;
use p3_matrix::bitrev::BitReversibleMatrix;

use crate::Mat;

/// The default coset shift of B's LDE domains: the field's multiplicative
/// generator, outside every two-adic subgroup.
pub fn default_shift<F: TwoAdicField>() -> F {
    F::GENERATOR
}

/// Asserts that `m`'s height is a power of two and that the evaluation
/// domain (height times `2^log_blowup`) fits `F`'s two-adicity.
fn check_shape<F: TwoAdicField>(m: &Mat<F>, log_blowup: usize) {
    let height = m.height();
    assert!(
        height.is_power_of_two(),
        "matrix height {height} is not a power of two"
    );
    let log_domain = height.trailing_zeros() as usize + log_blowup;
    assert!(
        log_domain <= F::TWO_ADICITY,
        "domain of size 2^{log_domain} exceeds the two-adicity {}",
        F::TWO_ADICITY
    );
}

/// The low-degree extension of `m`'s columns: each column the evaluations
/// of a polynomial of degree `< h` on `H` (`h` the height, natural order),
/// the result its evaluations on `shift · H'`, `|H'| = h · 2^log_blowup`, in
/// bit-reversed row order.
///
/// # Panics
///
/// If the height is not a power of two or the extended domain exceeds the
/// two-adicity.
pub fn lde_batch<F: TwoAdicField + Ord>(m: Mat<F>, log_blowup: usize, shift: F) -> Mat<F> {
    check_shape(&m, log_blowup);
    Radix2DitParallel::default()
        .coset_lde_batch(m, log_blowup, shift)
        .bit_reverse_rows()
}

/// The coefficients of `m`'s columns, each the evaluations of a polynomial
/// of degree `< h` on `H` in natural order: row `i` of the result holds the
/// coefficients of `x^i`.
///
/// # Panics
///
/// If the height is not a power of two or exceeds the two-adicity.
pub fn coeffs_from_evals<F: TwoAdicField + Ord>(m: Mat<F>) -> Mat<F> {
    check_shape(&m, 0);
    Radix2DitParallel::default().idft_batch(m)
}

/// The coefficients of `m`'s columns, each the evaluations of a polynomial
/// of degree `< h` (`h` the height) on the coset `shift · H` in bit-reversed
/// row order, as [`lde_batch`] and [`evals_on_coset`] store them: row `i` of
/// the result holds the coefficients of `x^i`.
///
/// # Panics
///
/// If the height is not a power of two or exceeds the two-adicity.
pub fn coeffs_from_coset_evals<F: TwoAdicField + Ord>(m: Mat<F>, shift: F) -> Mat<F> {
    check_shape(&m, 0);
    let natural = m.bit_reverse_rows().to_row_major_matrix();
    let mut coeffs = Radix2DitParallel::default().idft_batch(natural);
    // q(shift · y) has the coefficients c_i · shift^i: undo the scaling.
    if shift != F::ONE {
        scale_rows(&mut coeffs, shift.inverse());
    }
    coeffs
}

/// The evaluations on `shift · H'` (`|H'| = h · 2^log_blowup`), in
/// bit-reversed row order, of the polynomials whose coefficients are the
/// columns of `coeffs` (row `i` the coefficients of `x^i`).
///
/// # Panics
///
/// If the height is not a power of two or the extended domain exceeds the
/// two-adicity.
pub fn evals_on_coset<F: TwoAdicField + Ord>(
    mut coeffs: Mat<F>,
    log_blowup: usize,
    shift: F,
) -> Mat<F> {
    check_shape(&coeffs, log_blowup);
    // p(shift · y) has the coefficients c_i · shift^i: evaluate it on H'.
    if shift != F::ONE {
        scale_rows(&mut coeffs, shift);
    }
    let padded = coeffs.values.len() << log_blowup;
    coeffs.values.resize(padded, F::ZERO);
    Radix2DitParallel::default()
        .dft_batch_padded(coeffs, log_blowup)
        .bit_reverse_rows()
}

/// Multiplies row `i` of `m` by `shift^i`, in blocks of rows (in parallel
/// with the `parallel` feature; the result does not depend on it).
fn scale_rows<F: TwoAdicField>(m: &mut Mat<F>, shift: F) {
    const BLOCK_ROWS: usize = 1 << 10;
    let width = m.width;
    if width == 0 {
        return;
    }
    let scale_block = |(b, block): (usize, &mut [F])| {
        let mut power = shift.exp_u64((b * BLOCK_ROWS) as u64);
        for row in block.chunks_mut(width) {
            for v in row {
                *v *= power;
            }
            power *= shift;
        }
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        m.values
            .par_chunks_mut(BLOCK_ROWS * width)
            .enumerate()
            .for_each(scale_block);
    }
    #[cfg(not(feature = "parallel"))]
    m.values
        .chunks_mut(BLOCK_ROWS * width)
        .enumerate()
        .for_each(scale_block);
}
