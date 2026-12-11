//! The quotient's numerator: the random linear combination of every
//! constraint — the AIR's, then LogUp's ([`super::logup`]) — on the
//! quotient domain, from the low-degree extensions of the traces. Dividing
//! it by `Z_H(x) = x^N − 1` gives the quotient, of degree
//! `< (D − 1)·N` for `D` the largest constraint degree.
//!
//! Every constraint holds on every row of `H`, the next row of the last
//! being row 0 (no transition selector is implied): the statement AIRs'
//! next-row constraints are selected off on the last row, and LogUp's
//! accumulator wraps (module `logup`).
//!
//! Conventions: the quotient domain is a coset `s·H'` of `|H'| = Q = N·B`
//! points (`B` a power of two, `s^Q ≠ 1`, so no point is in `H`), every
//! matrix on it in bit-reversed row order as [`crate::ntt`] computes them;
//! the next row of stored row `r` is stored row `rev(rev(r) + B mod Q)`
//! ([`next_row`]).

use p3_field::{
    ExtensionField, Field, PackedFieldExtension, PackedValue, PrimeCharacteristicRing,
    TwoAdicField, batch_multiplicative_inverse,
};
use p3_matrix::Matrix;

use super::logup::{self, LogUpLayout};
use super::program::{Program, RowView};
use crate::binding::Batching;
use crate::domain::Coset;
use crate::field::combine_basis;
use crate::mat::flatten_ext;
use crate::{Mat, ntt};

/// The coefficients of the random linear combination of the constraints
/// (§12.2 `batching`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Alphas<EF> {
    /// `1, α, α², …`: constraint `i` (AIR then LogUp order) takes `α^i`.
    Powers(EF),
    /// One independent challenge per constraint, in order.
    Independent(Vec<EF>),
}

impl<EF: Field> Alphas<EF> {
    /// Which batching the coefficients follow.
    pub fn batching(&self) -> Batching {
        match self {
            Self::Powers(_) => Batching::Powers,
            Self::Independent(_) => Batching::Independent,
        }
    }

    /// The coefficients of `n` constraints.
    ///
    /// # Panics
    ///
    /// For independent challenges of another count.
    pub fn coefficients(&self, n: usize) -> Vec<EF> {
        match self {
            Self::Powers(alpha) => alpha.powers().take(n).collect(),
            Self::Independent(v) => {
                assert_eq!(v.len(), n, "one challenge per constraint");
                v.clone()
            }
        }
    }
}

/// The traces' low-degree extensions on the quotient domain (bit-reversed
/// rows, module documentation).
#[derive(Clone, Copy, Debug)]
pub struct Ldes<'a, F, EF> {
    /// The quotient domain `s·H'`.
    pub domain: Coset<F>,
    /// The main trace's.
    pub main: &'a Mat<F>,
    /// The preprocessed trace's (width 0 without one).
    pub prep: &'a Mat<F>,
    /// The auxiliary (LogUp) trace's (width 0 without interactions).
    pub aux: &'a Mat<EF>,
    /// Each periodic column on the domain ([`periodic_on`]).
    pub periodic: &'a [Vec<F>],
}

/// The reversal of the low `bits` bits of `x`.
fn reverse_bits(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// The stored row of the next point of stored row `r`: the point times
/// `ω_N`, on a bit-reversed domain of `2^log_q` points with
/// `2^log_blowup = Q/N`.
pub fn next_row(r: usize, log_q: usize, log_blowup: usize) -> usize {
    let natural = reverse_bits(r, log_q);
    let next = (natural + (1 << log_blowup)) & ((1 << log_q) - 1);
    reverse_bits(next, log_q)
}

/// The periodic columns of `program` on the quotient `domain`, each as `Q`
/// values in bit-reversed row order: a column `c` of period `p` is the
/// polynomial `f(X^{N/p})`, `f` interpolating `c` on the subgroup of order
/// `p`.
pub fn periodic_on<F: TwoAdicField + Ord>(program: &Program<F>, domain: &Coset<F>) -> Vec<Vec<F>> {
    let n = program.height();
    let log_q = domain.log_n();
    let log_blowup = log_q - n.trailing_zeros() as usize;
    program
        .periodic()
        .iter()
        .map(|column| {
            let p = column.len();
            let shift = domain.shift().exp_u64((n / p) as u64);
            let lde = ntt::lde_batch(Mat::new(column.clone(), 1), log_blowup, shift);
            let log_m = p.trailing_zeros() as usize + log_blowup;
            let m = 1 << log_m;
            (0..1 << log_q)
                .map(|r| lde.values[reverse_bits(reverse_bits(r, log_q) % m, log_m)])
                .collect()
        })
        .collect()
}

/// The low-degree extension of an extension-field matrix (its base
/// coordinates extended column by column), in bit-reversed row order.
pub fn lde_ext<F, EF>(m: &Mat<EF>, log_blowup: usize, shift: F) -> Mat<EF>
where
    F: TwoAdicField + Ord,
    EF: ExtensionField<F>,
{
    if m.width == 0 {
        return Mat::new(Vec::new(), 0);
    }
    let lde = ntt::lde_batch(flatten_ext::<F, EF>(m), log_blowup, shift);
    let values = lde
        .values
        .chunks_exact(EF::DIMENSION)
        .map(combine_basis::<F, EF>)
        .collect();
    Mat::new(values, m.width)
}

/// The largest constraint degree `D`, the AIR's and LogUp's, in units of
/// the trace length (a cell, a periodic column and a selector of degree 1):
/// the numerator has degree at most `D` times the degree of its inputs, so
/// on the unmasked trace the quotient has degree `< (D − 1)·N`.
pub fn quotient_degree<F: Field>(program: &Program<F>, layout: &LogUpLayout) -> usize {
    program.degree().max(layout.degree())
}

/// The total number of constraints: the AIR's then LogUp's.
pub fn num_constraints<F: Field>(program: &Program<F>, layout: &LogUpLayout) -> usize {
    program.constraints().len() + layout.num_constraints()
}

/// The combination `Σ_i a_i · C_i` of every constraint at one point (the
/// verifier's out-of-domain check, and the scalar reference of
/// [`numerator`]): the AIR's constraints from `row`, then LogUp's from
/// the auxiliary row `aux` and the accumulator on the next row
/// `acc_next`, with the coefficients `coefficients`.
///
/// # Panics
///
/// If `coefficients` has not one entry per constraint.
#[allow(clippy::too_many_arguments)]
pub fn combine_at<F: Field, EF: ExtensionField<F>>(
    program: &Program<F>,
    layout: &LogUpLayout,
    row: &RowView<'_, EF, F>,
    aux: &[EF],
    acc_next: EF,
    challenges: (EF, EF),
    coefficients: &[EF],
) -> EF {
    assert_eq!(
        coefficients.len(),
        num_constraints(program, layout),
        "one coefficient per constraint"
    );
    let mut values = Vec::new();
    program.eval_nodes(row, &mut values);
    let mut logup = Vec::new();
    logup::constraints(
        program,
        layout,
        &values,
        aux,
        acc_next,
        row.first,
        row.publics,
        challenges,
        &mut logup,
    );
    let air = program.constraints().iter().map(|&c| values[c]);
    air.chain(logup)
        .zip(coefficients)
        .map(|(c, &a)| a * c)
        .sum()
}

/// The selectors at every point of the quotient domain (stored order):
/// `L_0`, `L_{N−1}`, `X − ω^{N−1}`.
fn selectors<F: TwoAdicField>(domain: &Coset<F>, n: usize) -> [Vec<F>; 3] {
    let log_q = domain.log_n();
    let natural = domain.elements();
    let points: Vec<F> = (0..natural.len())
        .map(|r| natural[reverse_bits(r, log_q)])
        .collect();
    let log_n = n.trailing_zeros() as usize;
    let omega_last = F::two_adic_generator(log_n).inverse();
    let n_f = F::from_usize(n);
    let z: Vec<F> = points
        .iter()
        .map(|&x| x.exp_power_of_2(log_n) - F::ONE)
        .collect();
    let inv_first = batch_multiplicative_inverse(
        &points
            .iter()
            .map(|&x| (x - F::ONE) * n_f)
            .collect::<Vec<_>>(),
    );
    let inv_last = batch_multiplicative_inverse(
        &points
            .iter()
            .map(|&x| (x - omega_last) * n_f)
            .collect::<Vec<_>>(),
    );
    let first = z.iter().zip(&inv_first).map(|(&z, &i)| z * i).collect();
    let last = z
        .iter()
        .zip(&inv_last)
        .map(|(&z, &i)| z * omega_last * i)
        .collect();
    let transition = points.iter().map(|&x| x - omega_last).collect();
    [first, last, transition]
}

/// The numerator `Σ_i a_i · C_i(x)` at every point `x` of the quotient
/// domain (stored, bit-reversed order), from the traces' extensions
/// `ldes`, the public values, the LogUp challenges and the combination's
/// coefficients (AIR constraints first, then LogUp's). Evaluated
/// `F::Packing::WIDTH` points at a time, in parallel with the `parallel`
/// feature (the result does not depend on it).
///
/// # Panics
///
/// If a matrix is not on the domain (height `Q`, the program's widths), if
/// `Q` is not a multiple of `N` or below `(D − 1)·N` ([`quotient_degree`]:
/// the domain would not determine the quotient), if a domain point is in
/// `H` (`s^Q = 1`), or for independent challenges of another count.
pub fn numerator<F, EF>(
    program: &Program<F>,
    layout: &LogUpLayout,
    ldes: &Ldes<'_, F, EF>,
    publics: &[F],
    challenges: (EF, EF),
    alphas: &Alphas<EF>,
) -> Vec<EF>
where
    F: TwoAdicField,
    EF: ExtensionField<F>,
{
    let n = program.height();
    let domain = ldes.domain;
    let (q, log_q) = (domain.size(), domain.log_n());
    assert!(
        q >= n && q.is_multiple_of(n),
        "quotient domain of {q} points"
    );
    let degree = quotient_degree(program, layout);
    assert!(
        q >= degree.saturating_sub(1) * n,
        "quotient domain of {q} points below (D − 1)·N = ({degree} − 1)·{n}"
    );
    let log_blowup = log_q - n.trailing_zeros() as usize;
    assert!(
        domain.shift().exp_u64(q as u64) != F::ONE,
        "the quotient domain meets H"
    );
    assert_eq!(ldes.main.height(), q, "main extension height");
    assert_eq!(ldes.main.width(), program.main_width(), "main width");
    assert_eq!(ldes.prep.width(), program.prep().width(), "prep width");
    assert!(ldes.prep.width() == 0 || ldes.prep.height() == q);
    assert_eq!(ldes.aux.width(), layout.num_columns(), "aux width");
    assert!(ldes.aux.width() == 0 || ldes.aux.height() == q);
    assert_eq!(ldes.periodic.len(), program.periodic().len());
    assert!(ldes.periodic.iter().all(|c| c.len() == q));
    let coefficients = alphas.coefficients(num_constraints(program, layout));
    let logup_prep = logup::LogUpPrep::new(program, layout, publics, challenges);
    let [first, last, transition] = selectors(&domain, n);
    let next: Vec<usize> = (0..q).map(|r| next_row(r, log_q, log_blowup)).collect();

    type P<F> = <F as Field>::Packing;
    let width = P::<F>::WIDTH;
    assert!(
        q.is_multiple_of(width),
        "the domain is a multiple of the packing"
    );
    let mut out = vec![EF::ZERO; q];
    type State<F, EF> = (Vec<P<F>>, Vec<<EF as ExtensionField<F>>::ExtensionPacking>);
    let block = |(b, out): (usize, &mut [EF]), (values, logup): &mut State<F, EF>| {
        let r0 = b * width;
        let column = |m: &Mat<F>, c: usize, rows: &dyn Fn(usize) -> usize| -> P<F> {
            P::<F>::from_fn(|l| m.values[rows(r0 + l) * m.width + c])
        };
        let here = |r: usize| r;
        let there = |r: usize| next[r];
        let main: Vec<P<F>> = (0..ldes.main.width)
            .map(|c| column(ldes.main, c, &here))
            .collect();
        let main_next: Vec<P<F>> = (0..ldes.main.width)
            .map(|c| {
                if program.next_main().binary_search(&c).is_ok() {
                    column(ldes.main, c, &there)
                } else {
                    P::<F>::ZERO
                }
            })
            .collect();
        let prep: Vec<P<F>> = (0..ldes.prep.width)
            .map(|c| column(ldes.prep, c, &here))
            .collect();
        let prep_next: Vec<P<F>> = (0..ldes.prep.width)
            .map(|c| column(ldes.prep, c, &there))
            .collect();
        let periodic: Vec<P<F>> = ldes
            .periodic
            .iter()
            .map(|c| P::<F>::from_fn(|l| c[r0 + l]))
            .collect();
        let at = |v: &[F]| P::<F>::from_fn(|l| v[r0 + l]);
        let row = RowView {
            main: &main,
            next: &main_next,
            prep: &prep,
            prep_next: &prep_next,
            periodic: &periodic,
            publics,
            first: at(&first),
            last: at(&last),
            transition: at(&transition),
        };
        program.eval_nodes(&row, values);
        let aux_width = ldes.aux.width;
        let aux: Vec<EF::ExtensionPacking> = (0..aux_width)
            .map(|c| {
                EF::ExtensionPacking::from_ext_fn(|l| ldes.aux.values[(r0 + l) * aux_width + c])
            })
            .collect();
        logup.clear();
        if aux_width > 0 {
            let acc = layout.accumulator();
            let acc_next = EF::ExtensionPacking::from_ext_fn(|l| {
                ldes.aux.values[next[r0 + l] * aux_width + acc]
            });
            logup::constraints_prepared(
                program,
                layout,
                &logup_prep,
                values,
                &aux,
                acc_next,
                row.first,
                logup,
            );
        }
        let air = program.constraints().iter().map(|&c| values[c]);
        let mut acc = EF::ExtensionPacking::ZERO;
        let mut coefficients = coefficients.iter();
        for (v, &a) in air.zip(&mut coefficients) {
            acc += EF::ExtensionPacking::from(a) * v;
        }
        for (&v, &a) in logup.iter().zip(coefficients) {
            acc += v * a;
        }
        for (l, o) in out.iter_mut().enumerate() {
            *o = acc.extract(l);
        }
    };
    let init = || -> State<F, EF> { (Vec::new(), Vec::new()) };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        out.par_chunks_mut(width)
            .enumerate()
            .for_each_init(init, |state, chunk| block(chunk, state));
    }
    #[cfg(not(feature = "parallel"))]
    {
        let mut state = init();
        for chunk in out.chunks_mut(width).enumerate() {
            block(chunk, &mut state);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use p3_goldilocks::Goldilocks;
    use p3_koala_bear::KoalaBear;

    use super::*;

    /// The numerator's batch-inverted selectors are the verifier's
    /// ([`Coset`]'s, which it evaluates at `ζ`): the first- and last-row
    /// Lagrange polynomials of `H` and `X − ω^{−1}`, at every point of the
    /// quotient domain (`tests/domain.rs` checks them off it).
    fn selectors_match_domain<F: TwoAdicField>() {
        for (log_n, log_q) in [(0, 1), (1, 2), (3, 5), (6, 7)] {
            let n = 1usize << log_n;
            let domain = Coset::new(log_q, ntt::default_shift::<F>());
            let h = Coset::<F>::subgroup(log_n);
            let [first, last, transition] = selectors(&domain, n);
            let natural = domain.elements();
            for r in 0..domain.size() {
                let x = natural[reverse_bits(r, log_q)];
                assert_eq!(first[r], h.first_row_selector_at(x), "L_0 at row {r}");
                assert_eq!(last[r], h.last_row_selector_at(x), "L_(N-1) at row {r}");
                assert_eq!(transition[r], x - h.generator().inverse(), "X - w^-1");
            }
        }
    }

    #[test]
    fn selectors_match_domain_goldilocks() {
        selectors_match_domain::<Goldilocks>();
    }

    #[test]
    fn selectors_match_domain_koala_bear() {
        selectors_match_domain::<KoalaBear>();
    }
}
