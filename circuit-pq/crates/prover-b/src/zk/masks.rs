//! The masks of spec §12.6: the trace columns randomized over the base field
//! (HAK §3 Protocol 3, `ŵ = w + Z_H·r`) and the masked canonical
//! decomposition of the quotient (HAK §4.1, eqs. (7)–(8)).
//!
//! Polynomials are coefficient matrices: row `j` the coefficients of `X^j`,
//! one column per polynomial; an extension-field polynomial is `k` columns,
//! its coordinates in `BasedVectorSpace` order.

use p3_field::Field;
use pq_primitives::Suite;
use pq_prover::ProofRng;

use crate::Mat;
use crate::zk::rng;

/// A trace mask: the `h` coefficients of `r` for each of `width` columns,
/// drawn coefficient by coefficient, each over the columns in order (spec
/// §12.6, *Randomness*): row `j` holds coefficient `j` of every column.
pub fn draw_trace<S: Suite>(rng: &mut ProofRng<S>, h: usize, width: usize) -> Mat<S::F> {
    rng::matrix(rng, h, width)
}

/// `ŵ = w + Z_H·r` for every column: `coeffs` holds `w` (`T` rows, `w` of
/// degree `< n`), `r` the mask (`h ≤ n` rows, [`draw_trace`]); with `Z_H =
/// X^n − 1`, coefficient `j` loses `r_j` and coefficient `n + j` gains it.
///
/// # Panics
///
/// If the widths differ, `h > n`, or `coeffs` has fewer than `n + h` rows.
pub fn mask_trace<F: Field>(coeffs: &mut Mat<F>, n: usize, r: &Mat<F>) {
    let w = coeffs.width;
    let h = r.values.len() / r.width.max(1);
    assert_eq!(r.width, w.max(1), "one mask column per trace column");
    assert!(h <= n, "a mask of degree {h} on a trace of {n} rows");
    assert!(coeffs.values.len() >= (n + h) * w, "room for the mask");
    if w == 0 {
        return;
    }
    for j in 0..h {
        let mask = &r.values[j * w..(j + 1) * w];
        for (c, &m) in mask.iter().enumerate() {
            coeffs.values[j * w + c] -= m;
            coeffs.values[(n + j) * w + c] += m;
        }
    }
}

/// The quotient masks `t_0, …, t_{d−2}` (`d − 1` of them), each `h`
/// coefficients of `k` coordinates, drawn mask by mask, coefficient by
/// coefficient (spec §12.6): mask `i` is a `h × k` matrix.
pub fn draw_quotient<S: Suite>(
    rng: &mut ProofRng<S>,
    d: usize,
    h: usize,
    k: usize,
) -> Vec<Mat<S::F>> {
    (0..d.saturating_sub(1))
        .map(|_| rng::matrix(rng, h, k))
        .collect()
}

/// The masked chunks `q̂_0, …, q̂_{d−1}` of spec §12.6 as a `t × (k·d)`
/// coefficient matrix (chunk `i` in columns `i·k … i·k + k − 1`), from the
/// quotient's coefficients `q` (`k` columns; rows beyond them zero), the
/// chunk length `k̂`, the masks `t_i` ([`draw_quotient`], `h = t − k̂` rows
/// each) and the tested degree `t`:
///
/// `q̂_0 = q_0 + X^{k̂}·t_0`, `q̂_i = q_i + X^{k̂}·t_i − t_{i−1}`,
/// `q̂_{d−1} = q_{d−1} − t_{d−2}`, `q_i` the coefficients
/// `i·k̂ … (i + 1)·k̂ − 1` of `q`; their sum `Σ X^{i·k̂}·q̂_i` is `q`.
///
/// # Panics
///
/// If the masks are not `d − 1` matrices of `t − k̂` rows and `k` columns.
pub fn split_quotient<F: Field>(
    q: &Mat<F>,
    chunk: usize,
    d: usize,
    masks: &[Mat<F>],
    t: usize,
) -> Mat<F> {
    let k = q.width;
    let h = t - chunk;
    assert_eq!(masks.len(), d.saturating_sub(1), "d − 1 masks");
    assert!(
        masks
            .iter()
            .all(|m| m.width == k && m.values.len() == h * k),
        "masks of {h} coefficients"
    );
    let rows = q.values.len() / k;
    let width = k * d;
    let mut out = vec![F::ZERO; t * width];
    for i in 0..d {
        let col = i * k;
        // q_i: coefficients i·k̂ … (i+1)·k̂ − 1.
        for j in 0..chunk {
            let src = i * chunk + j;
            if src >= rows {
                break;
            }
            out[j * width + col..j * width + col + k]
                .copy_from_slice(&q.values[src * k..(src + 1) * k]);
        }
        // + X^{k̂}·t_i.
        if let Some(m) = masks.get(i) {
            for j in 0..h {
                for c in 0..k {
                    out[(chunk + j) * width + col + c] += m.values[j * k + c];
                }
            }
        }
        // − t_{i−1}.
        if i > 0 {
            let m = &masks[i - 1];
            for j in 0..h {
                for c in 0..k {
                    out[j * width + col + c] -= m.values[j * k + c];
                }
            }
        }
    }
    Mat::new(out, width)
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_goldilocks::Goldilocks;

    use super::*;

    type F = Goldilocks;

    fn f(x: u64) -> F {
        F::from_u64(x)
    }

    #[test]
    fn trace_mask_vanishes_on_h() {
        // w = 1 + 2X on H of order 4, r = 5 + 7X: ŵ = w + (X^4 − 1)·r.
        let mut c = Mat::new(
            vec![
                f(1),
                f(2),
                F::ZERO,
                F::ZERO,
                F::ZERO,
                F::ZERO,
                F::ZERO,
                F::ZERO,
            ],
            1,
        );
        mask_trace(&mut c, 4, &Mat::new(vec![f(5), f(7)], 1));
        let expect = [1 - 5i64, 2 - 7, 0, 0, 5, 7, 0, 0];
        for (got, &e) in c.values.iter().zip(&expect) {
            let e = if e < 0 {
                -F::from_u64(e.unsigned_abs())
            } else {
                F::from_u64(e as u64)
            };
            assert_eq!(*got, e);
        }
    }

    #[test]
    fn chunks_sum_to_the_quotient() {
        // q of 10 coefficients, t = 8, h = 3: k̂ = 5, d = 2.
        let q: Vec<F> = (1..=10).map(f).collect();
        let q = Mat::new(q, 1);
        let masks = vec![Mat::new(vec![f(100), f(200), f(300)], 1)];
        let chunks = split_quotient(&q, 5, 2, &masks, 8);
        assert_eq!(chunks.width, 2);
        // Σ X^{i·5}·q̂_i, as 13 coefficients.
        let mut sum = [F::ZERO; 13];
        for i in 0..2 {
            for j in 0..8 {
                sum[i * 5 + j] += chunks.values[j * 2 + i];
            }
        }
        for (j, s) in sum.iter().enumerate() {
            let e = if j < 10 { f(j as u64 + 1) } else { F::ZERO };
            assert_eq!(*s, e, "coefficient {j}");
        }
        // The masks are in the chunks: q̂_0's top coefficients are t_0.
        assert_eq!(chunks.values[5 * 2], f(100));
    }
}
