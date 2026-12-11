//! B's LogUp: the bus argument over the [`Program`]'s interactions, with
//! one pair of challenges `(α, β)` from the extension field `EF`, fraction
//! columns grouped by degree ([`LogUpLayout`]), and one running-sum
//! accumulator that starts at 0 on the first row and wraps back to 0 after
//! the last: no partial sum is published (review Z2).
//!
//! # The argument
//!
//! Interaction `i` (bus `b_i`, tuple `(f_{i,1}, …, f_{i,w})`, multiplicity
//! `m_i`) contributes `m_i / d_i` on every row, with the fingerprint
//!
//! `d_i = α − (b_i + Σ_{j=1}^{w} β^j · f_{i,j})`,
//!
//! `b_i` the bus index (its order of first use in the AIR, an element of
//! the base field): the bus index is element 0 of the tuple, so one pair of
//! challenges serves every bus. The buses balance iff `Σ_rows Σ_i m_i/d_i =
//! 0` (with high probability over `α`, `β`).
//!
//! The interactions are grouped, in AIR order, into *fraction columns*: a
//! column `g_j` holds `Σ_{i ∈ G_j} m_i / d_i`, constrained by
//!
//! `g_j · Π_{i ∈ G_j} d_i − Σ_{i ∈ G_j} m_i · Π_{k ∈ G_j, k ≠ i} d_k = 0`,
//!
//! of degree `max(1 + Σ deg d_i, max_i (deg m_i + Σ_{k ≠ i} deg d_k))`. An
//! interaction joins the current group while the group's degree stays
//! within the budget `max(AIR degree, 2)`, else it opens a new group (an
//! interaction whose degree alone exceeds the budget is a group of its
//! own). The accumulator `φ` (the last auxiliary column) satisfies, on every
//! row of `H`, the next row of the last being row 0,
//!
//! `φ(ωx) − φ(x) − Σ_j g_j(x) = 0` (degree 1), and `L_0(x) · φ(x) = 0`
//! (degree 2):
//!
//! `φ` is 0 on row 0 and `φ(r) = Σ_{r' < r} Σ_j g_j(r')`; the transition
//! out of the last row reads `φ(0) = 0`, so it holds iff the whole sum is
//! 0 — the buses balance, and nothing is published. The constraints are
//! appended to the AIR's in this order: the fraction columns', the
//! accumulator's transition, its first-row boundary.

use p3_field::{Algebra, ExtensionField, Field, TwoAdicField, batch_multiplicative_inverse};
use p3_matrix::Matrix;

use super::program::Program;
use crate::Mat;

/// The grouping of a program's interactions into fraction columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpLayout {
    fractions: Vec<Vec<usize>>,
    degree: usize,
}

/// Why the auxiliary trace cannot be built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogUpError {
    /// A fingerprint `d_i` is zero on some row: the challenges must be
    /// drawn again (a new attempt).
    ZeroDenominator,
}

impl core::fmt::Display for LogUpError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "a LogUp fingerprint is zero"),
        }
    }
}

impl std::error::Error for LogUpError {}

impl LogUpLayout {
    /// The grouping of `program`'s interactions (module documentation).
    pub fn new<F: Field>(program: &Program<F>) -> Self {
        let budget = program.degree().max(2);
        let denominator = |i: usize| -> usize {
            program.interactions()[i]
                .fields
                .iter()
                .map(|&f| program.node_degree(f))
                .max()
                .unwrap_or(0)
        };
        let count = |i: usize| program.node_degree(program.interactions()[i].count);
        let group_degree = |group: &[usize]| -> usize {
            let sum: usize = group.iter().map(|&i| denominator(i)).sum();
            group
                .iter()
                .map(|&i| count(i) + sum - denominator(i))
                .max()
                .unwrap_or(0)
                .max(1 + sum)
        };
        let mut fractions: Vec<Vec<usize>> = Vec::new();
        for i in 0..program.interactions().len() {
            let fits = fractions.last().is_some_and(|group| {
                let mut extended = group.clone();
                extended.push(i);
                group_degree(&extended) <= budget
            });
            match fractions.last_mut() {
                Some(group) if fits => group.push(i),
                _ => fractions.push(vec![i]),
            }
        }
        let degree = if fractions.is_empty() {
            0
        } else {
            fractions
                .iter()
                .map(|g| group_degree(g))
                .max()
                .unwrap_or(0)
                .max(2)
        };
        Self { fractions, degree }
    }

    /// The fraction columns: each the interactions it sums, in AIR order.
    pub fn fractions(&self) -> &[Vec<usize>] {
        &self.fractions
    }

    /// The largest degree of a LogUp constraint (`0` without interactions).
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// The auxiliary columns (over `EF`): the fraction columns, then the
    /// accumulator; none without interactions.
    pub fn num_columns(&self) -> usize {
        if self.fractions.is_empty() {
            0
        } else {
            self.fractions.len() + 1
        }
    }

    /// The LogUp constraints: one per fraction column, the accumulator's
    /// transition and its first-row boundary; none without interactions.
    pub fn num_constraints(&self) -> usize {
        if self.fractions.is_empty() {
            0
        } else {
            self.fractions.len() + 2
        }
    }

    /// The accumulator's column: the last auxiliary column.
    pub fn accumulator(&self) -> usize {
        self.fractions.len()
    }
}

/// `1, β, β², …, β^{max width}`.
fn beta_powers<F: Field, EF: ExtensionField<F>>(program: &Program<F>, beta: EF) -> Vec<EF> {
    let width = program
        .interactions()
        .iter()
        .map(|i| i.fields.len())
        .max()
        .unwrap_or(0);
    beta.powers().take(width + 1).collect()
}

/// The combined tuple `b_i + Σ_j β^j · f_{i,j}` of interaction `i` from the
/// node values (`powers` = `1, β, β², …`).
fn combined<F, V, E, EF>(program: &Program<F>, i: usize, values: &[V], powers: &[EF]) -> E
where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    let interaction = &program.interactions()[i];
    let bus = E::from(EF::from_usize(interaction.bus));
    interaction
        .fields
        .iter()
        .zip(&powers[1..])
        .fold(bus, |acc, (&f, &p)| acc + E::from(p) * values[f])
}

/// The fingerprint `d_i = α − (b_i + Σ_j β^j·f_{i,j})` of interaction `i`
/// from the node values.
fn fingerprint<F, V, E, EF>(
    program: &Program<F>,
    i: usize,
    values: &[V],
    alpha: EF,
    powers: &[EF],
) -> E
where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    E::from(alpha) - combined::<F, V, E, EF>(program, i, values, powers)
}

/// The `α` that zeroes the fingerprint of interaction `i` on row `r` of the
/// trace `main` for `β`: `b_i + Σ_j β^j·f_{i,j}(row r)`. Test hooks force a
/// zero denominator with it (spec §12.6, restarts).
pub fn zeroing_alpha<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    main: &Mat<F>,
    publics: &[F],
    (i, r): (usize, usize),
    beta: EF,
) -> EF {
    let powers = beta_powers(program, beta);
    let values = program.trace_row_values(main, publics, r);
    combined::<F, F, EF, EF>(program, i, &values, &powers)
}

/// The sum `Σ_i m_i / d_i` of row `r` of the trace `main`, from its
/// interactions (the term the row adds to the running sum).
///
/// # Errors
///
/// [`LogUpError::ZeroDenominator`] if a fingerprint is zero on the row.
pub fn row_sum<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    main: &Mat<F>,
    publics: &[F],
    r: usize,
    (alpha, beta): (EF, EF),
) -> Result<EF, LogUpError> {
    let powers = beta_powers(program, beta);
    let values = program.trace_row_values(main, publics, r);
    let mut sum = EF::ZERO;
    for (i, interaction) in program.interactions().iter().enumerate() {
        let d: EF = fingerprint(program, i, &values, alpha, &powers);
        if d.is_zero() {
            return Err(LogUpError::ZeroDenominator);
        }
        sum += d.inverse() * values[interaction.count];
    }
    Ok(sum)
}

/// The auxiliary (LogUp) trace of `main` with `publics` and the challenges
/// `(α, β)`: `N` rows of [`LogUpLayout::num_columns`] extension elements,
/// the fraction columns then the accumulator (0 on row 0). Its closing sum
/// ([`closing`]) is 0 iff the buses balance (with high probability).
///
/// # Errors
///
/// [`LogUpError::ZeroDenominator`] if a fingerprint is zero on some row
/// (whatever its multiplicity): the attempt restarts with new challenges.
pub fn aux_trace<F: TwoAdicField, EF: ExtensionField<F>>(
    program: &Program<F>,
    layout: &LogUpLayout,
    main: &Mat<F>,
    publics: &[F],
    (alpha, beta): (EF, EF),
) -> Result<Mat<EF>, LogUpError> {
    let width = layout.num_columns();
    let n = program.height();
    if width == 0 {
        return Ok(Mat::new(Vec::new(), 0));
    }
    let powers = beta_powers(program, beta);
    let k = program.interactions().len();
    let mut denominators: Vec<EF> = Vec::with_capacity(n * k);
    let mut counts: Vec<F> = Vec::with_capacity(n * k);
    for r in 0..n {
        let values = program.trace_row_values(main, publics, r);
        for (i, interaction) in program.interactions().iter().enumerate() {
            let d: EF = fingerprint(program, i, &values, alpha, &powers);
            if d.is_zero() {
                return Err(LogUpError::ZeroDenominator);
            }
            denominators.push(d);
            counts.push(values[interaction.count]);
        }
    }
    let inverses = batch_multiplicative_inverse(&denominators);
    let mut aux = vec![EF::ZERO; n * width];
    let mut acc = EF::ZERO;
    for r in 0..n {
        let row = &mut aux[r * width..(r + 1) * width];
        row[layout.accumulator()] = acc;
        for (j, group) in layout.fractions().iter().enumerate() {
            row[j] = group
                .iter()
                .map(|&i| inverses[r * k + i] * counts[r * k + i])
                .sum();
            acc += row[j];
        }
    }
    Ok(Mat::new(aux, width))
}

/// The running sum after the last row, `φ(N − 1) + Σ_j g_j(N − 1)`: what
/// the accumulator's transition out of the last row compares with
/// `φ(0) = 0`. Zero iff the buses balance (with high probability); never
/// published.
///
/// # Panics
///
/// If `aux` has no rows or no columns.
pub fn closing<EF: Field>(layout: &LogUpLayout, aux: &Mat<EF>) -> EF {
    let last = aux.height() - 1;
    let row = &aux.values[last * aux.width..];
    row[layout.accumulator()] + row[..layout.accumulator()].iter().copied().sum::<EF>()
}

/// Appends the LogUp constraints' values at a point to `out` (module
/// documentation, in this order): from the program's node values `values`
/// at the point, the auxiliary row `aux` (the fraction columns then the
/// accumulator), the accumulator on the next row `acc_next`, and `L_0` at
/// the point. `V` is the base values' type (base field, packed, or the
/// extension at an out-of-domain point), `E` the extension values'.
#[allow(clippy::too_many_arguments)]
pub fn constraints<F, EF, V, E>(
    program: &Program<F>,
    layout: &LogUpLayout,
    values: &[V],
    aux: &[E],
    acc_next: E,
    first: V,
    (alpha, beta): (EF, EF),
    out: &mut Vec<E>,
) where
    F: Field,
    EF: ExtensionField<F>,
    V: Algebra<F> + Copy,
    E: Algebra<V> + Algebra<EF> + Copy,
{
    if layout.num_columns() == 0 {
        return;
    }
    let powers = beta_powers(program, beta);
    let mut sum = E::ZERO;
    for (j, group) in layout.fractions().iter().enumerate() {
        let d: Vec<E> = group
            .iter()
            .map(|&i| fingerprint(program, i, values, alpha, &powers))
            .collect();
        let product: E = d.iter().copied().product();
        let numerator = group.iter().enumerate().fold(E::ZERO, |acc, (a, &i)| {
            let others: E = d
                .iter()
                .enumerate()
                .filter(|&(b, _)| b != a)
                .map(|(_, &x)| x)
                .product();
            acc + others * values[program.interactions()[i].count]
        });
        out.push(aux[j] * product - numerator);
        sum += aux[j];
    }
    let acc = aux[layout.accumulator()];
    out.push(acc_next - acc - sum);
    out.push(acc * first);
}
