//! Multi-limb integers in multiplication limbs and carried column
//! identities (spec §2.6 O3).
//!
//! An integer is held in little-endian `m`-bit limbs ([`BigLimbs`], `m` =
//! 16 on Goldilocks, 8 on KoalaBear), never as one field element. An
//! integer identity `Σ products + Σ terms = Σ products' + Σ terms'` is
//! proven column by column: column `j` gathers the terms of weight
//! `2^{mj}` and its equation
//!
//! ```text
//! E_j + carry_{j−1} = [z_j] + 2^m·carry_j,       carry_{−1} = 0,
//! ```
//!
//! holds in `F_p`, with `E_j` the column's signed terms, `z_j` an optional
//! output limb and every carry range-checked. The last carry is 0. If every
//! column holds over the integers, weighting column `j` by `2^{mj}` and
//! summing telescopes the carries: the identity holds over the integers.
//!
//! *No wrap* (§2.6 O3): a column holds over the integers when its two sides
//! differ by less than `p`, i.e. when the values its terms can take at the
//! bounds the range checks enforce (not at the honest values) lie in a
//! window of fewer than `p` consecutive integers containing 0. Every column
//! is checked at build time (the builder panics otherwise), with each limb
//! in `[0, 2^m)` and each carry in its enforced range; [`assert_no_wrap`]
//! is the rule's unsigned form, with the spec's table.
//!
//! Costs: one gate row per product of two limb wires (a product with a
//! constant limb is a linear term), the linear terms in the free slots of
//! those rows or summed two per row, then the range checks of the output
//! limb and of the carry. Carries are range-checked to a multiple of 8 bits
//! where the no-wrap rule allows it (no top-byte row).

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use super::{RangedLimbs, gate, lin_folded, mul_limb_bits, split};
use crate::{CircuitBuilder, Wire};

/// A non-negative integer in little-endian `m`-bit limbs.
///
/// Invariant: every limb is a constant below `2^m`, or a wire range-checked
/// to `m` bits, with `2^m < p`. The gadgets' soundness arguments rest on
/// it, and [`Self::ranged`] hands it on as [`RangedLimbs`]. The fields are
/// private to this crate, so only its gadgets, which keep the invariant,
/// build one.
#[derive(Clone, Debug)]
pub struct BigLimbs {
    /// The limbs, least significant first.
    pub(crate) limbs: Vec<Wire>,
    /// The limb width.
    pub(crate) m: usize,
}

impl BigLimbs {
    /// The limbs, least significant first.
    pub fn limbs(&self) -> &[Wire] {
        &self.limbs
    }

    /// The limb width `m`.
    pub fn m(&self) -> usize {
        self.m
    }

    /// `limbs` of width `m` taken as an integer without any check (tests of
    /// the gadgets on unchecked operands).
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn assume_ranged(limbs: &[Wire], m: usize) -> Self {
        Self {
            limbs: limbs.to_vec(),
            m,
        }
    }

    /// The limb count.
    pub fn len(&self) -> usize {
        self.limbs.len()
    }

    /// No limb (the integer 0).
    pub fn is_empty(&self) -> bool {
        self.limbs.is_empty()
    }

    /// The limbs as [`RangedLimbs`] of `m` bits, for the borrow chains:
    /// this rests on the type's invariant.
    pub fn ranged(&self) -> RangedLimbs {
        RangedLimbs::proven(self.limbs.clone(), self.m)
    }
}

/// The multiplication limbs of an integer given in encoding limbs (§2.1,
/// §2.5) of `enc_bits` bits: each encoding limb is split on its own,
/// `e = Σ_{j<enc_bits/m} x_j·2^{mj}` with every `x_j < 2^m` ([`split`]),
/// `m` = [`mul_limb_bits`]. The result is the encoding limbs' parts in
/// order.
///
/// Sound (O3 "Multiplication limbs"): each split involves one encoding limb
/// only and both its sides are below `2^{enc_bits} < p`, so it holds over
/// the integers; it also proves `e < 2^{enc_bits}`, the encoding's range
/// check (§2.5). A split across two encoding limbs, a recomposition of a
/// 64-bit value as one field element, would alias modulo `p` (N3d).
///
/// # Panics
///
/// If `m` does not divide `enc_bits`, or `2^{enc_bits} ≥ p`.
pub fn from_encoding<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    enc: &[Wire],
    enc_bits: usize,
) -> BigLimbs {
    let m = mul_limb_bits::<S::F>();
    assert!(
        enc_bits > 0 && enc_bits.is_multiple_of(m),
        "from_encoding: m = {m} must divide the encoding width {enc_bits}"
    );
    let widths = vec![m; enc_bits / m];
    let limbs = enc.iter().flat_map(|&e| split(b, e, &widths)).collect();
    BigLimbs { limbs, m }
}

/// The constant `x` in [`mul_limb_bits`]-bit limbs: as many as `x` needs
/// (at least one).
pub fn constant_big<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &BigUint) -> BigLimbs {
    let m = mul_limb_bits::<S::F>();
    let n = (x.bits() as usize).div_ceil(m).max(1);
    constant_big_len(b, x, n)
}

/// The constant `x` in `n` limbs of [`mul_limb_bits`] bits.
///
/// # Panics
///
/// If `x ≥ 2^{mn}`.
pub(crate) fn constant_big_len<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    x: &BigUint,
    n: usize,
) -> BigLimbs {
    let m = mul_limb_bits::<S::F>();
    assert!(x.bits() as usize <= m * n, "{x} does not fit {n} limbs");
    let limbs = big_limbs(x, m, n)
        .into_iter()
        .map(|l| b.constant(S::F::from_u64(l)))
        .collect();
    BigLimbs { limbs, m }
}

/// `x` padded with zero limbs to `n` limbs (`x` unchanged if it has `n` or
/// more).
pub(crate) fn padded<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &BigLimbs, n: usize) -> BigLimbs {
    let mut limbs = x.limbs.clone();
    while limbs.len() < n {
        limbs.push(b.constant(S::F::ZERO));
    }
    BigLimbs { limbs, m: x.m }
}

/// The `n` `m`-bit limbs of `x mod 2^{mn}`, least significant first.
pub(crate) fn big_limbs(x: &BigUint, m: usize, n: usize) -> Vec<u64> {
    let mask = (BigUint::from(1u8) << m) - 1u8;
    (0..n)
        .map(|i| u64::try_from(&((x >> (m * i)) & &mask)).expect("an m-bit limb"))
        .collect()
}

/// The integer of limbs `vals` (canonical values) of `m` bits each.
pub(crate) fn from_limbs<F: PrimeField64>(vals: &[F], m: usize) -> BigUint {
    vals.iter().rev().fold(BigUint::ZERO, |acc, v| {
        (acc << m) + BigUint::from(v.as_canonical_u64())
    })
}

/// `x` as a field element.
pub(crate) fn from_i128<F: PrimeField64>(x: i128) -> F {
    let p = i128::from(F::ORDER_U64);
    F::from_u64(x.rem_euclid(p) as u64)
}

/// A no-wrap condition of §2.6 O3 that fails ([`check_no_wrap`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoWrap {
    /// The left side, `n·(2^m − 1)^2 + (2^w − 1) + (2^m − 1)`, reaches `p`.
    Left,
    /// The right side, `(2^m − 1) + 2^m·(2^w − 1)`, reaches `p`.
    Right,
    /// The honest carry does not fit `w` bits: a carry-in below `2^w`
    /// gives a carry-out `⌊left / 2^m⌋ ≥ 2^w`.
    Carry,
}

/// The no-wrap rule of §2.6 O3 for an unsigned product column of
/// `n_products` products of two `m`-bit limbs, one `m`-bit addend limb and
/// a `w`-bit carry in and out:
///
/// ```text
/// left:  n·(2^m − 1)^2 + (2^w − 1) + (2^m − 1) < p
/// right: (2^m − 1) + 2^m·(2^w − 1) < p
/// ```
///
/// and `w` large enough for the honest carries: with a carry-in below
/// `2^w`, the carry-out `⌊left / 2^m⌋` is below `2^w` too (a chain of such
/// columns keeps its carries in range). With power-of-two carry ranges this
/// gives the table of §2.6 O3 exactly (`tests/lottery.rs`): e.g. on
/// Goldilocks at most 2 147 516 416 products per column at `m = 16`
/// (`w = 47`), none at `m = 32`; on KoalaBear 16 448 at `m = 8` (`w = 22`),
/// none at `m = 16`.
pub fn check_no_wrap<F: PrimeField64>(n_products: usize, m: usize, w: usize) -> Result<(), NoWrap> {
    let p = u128::from(F::ORDER_U64);
    let lim = |k: usize| 1u128.checked_shl(k as u32).map(|x| x - 1);
    let (Some(lm), Some(lw)) = (lim(m), lim(w)) else {
        return Err(NoWrap::Right);
    };
    let left = (n_products as u128)
        .checked_mul(lm.checked_mul(lm).ok_or(NoWrap::Left)?)
        .and_then(|x| x.checked_add(lw))
        .and_then(|x| x.checked_add(lm))
        .ok_or(NoWrap::Left)?;
    if left >= p {
        return Err(NoWrap::Left);
    }
    let right = (lm + 1)
        .checked_mul(lw)
        .and_then(|x| x.checked_add(lm))
        .ok_or(NoWrap::Right)?;
    if right >= p {
        return Err(NoWrap::Right);
    }
    if left >> m > lw {
        return Err(NoWrap::Carry);
    }
    Ok(())
}

/// The two bounds of the no-wrap rule (§2.6 O3), at build time: a column
/// of `n_products` products of `m`-bit limbs, one addend limb and `w`-bit
/// carries holds over the integers.
///
/// # Panics
///
/// If either side, `n·(2^m − 1)^2 + (2^w − 1) + (2^m − 1)` or
/// `(2^m − 1) + 2^m·(2^w − 1)`, reaches `p` ([`NoWrap::Left`],
/// [`NoWrap::Right`] of [`check_no_wrap`]). Whether `w` holds the honest
/// carries ([`NoWrap::Carry`]) is completeness, not soundness: the gadgets
/// size each carry from the exact honest bound of its column.
///
/// So it accepts some columns that [`check_no_wrap`] refuses: on
/// Goldilocks `(1, 32, 0)`, one product of 32-bit limbs with no carry, has
/// a left side of `(2^32 − 1)^2 + (2^32 − 1) = p − 1 < p` and passes,
/// although its honest carry `2^32 − 1` does not fit 0 bits
/// ([`NoWrap::Carry`]). Such a column is sound (both sides below `p`) but
/// cannot be completed; "none at `m = 32`" in [`check_no_wrap`]'s table
/// counts that carry condition too.
pub fn assert_no_wrap<F: PrimeField64>(n_products: usize, m: usize, w: usize) {
    match check_no_wrap::<F>(n_products, m, w) {
        Err(e @ (NoWrap::Left | NoWrap::Right)) => panic!(
            "no wrap (§2.6 O3): {n_products} products of {m}-bit limbs with {w}-bit carries \
             reach p on the {e:?} side"
        ),
        Ok(()) | Err(NoWrap::Carry) => {}
    }
}

/// The internal wires of a carried identity (negative tests, costs).
#[derive(Clone, Debug)]
pub struct Columns {
    /// Each emitted column's carry-out wire: `carry_j + off_j`, range-checked
    /// to `widths[j]` bits; `None` where the carry is the constant 0 (the
    /// last column's, or a column whose carry is always 0). Where the last
    /// column only passes its carry-in to its output limb, that carry is the
    /// output limb (offset 0, `m` bits) and the column has no equation.
    pub carries: Vec<Option<Wire>>,
    /// The bytes of each carry's range check (the carry itself for a
    /// one-byte carry).
    pub carry_bytes: Vec<Vec<Wire>>,
    /// Each carry's offset `off_j ≥ 0`: the wire holds `carry_j + off_j`.
    pub offsets: Vec<i128>,
    /// Each carry's range-check width (0 for a constant carry).
    pub widths: Vec<usize>,
    /// Each emitted column's window `[min, max]`: the values its equation's
    /// left side minus right side can take at the enforced bounds (every
    /// limb in `[0, 2^m)`, every carry in its range). `max − min < p`.
    pub windows: Vec<(i128, i128)>,
}

/// [`mul_add`] with its output and carries.
#[derive(Clone, Debug)]
pub struct MulAddWires {
    /// `z = x·y + addend`.
    pub out: BigLimbs,
    /// The columns' carries.
    pub columns: Columns,
}

/// `z = x·y + addend` in `out_limbs` limbs of `m` bits (O3): in column `j`,
///
/// ```text
/// Σ_{a+c=j} x_a·y_c + carry_{j−1} + addend_j = z_j + 2^m·carry_j,
/// ```
///
/// every `z_j` range-checked to `m` bits, every `carry_j` to its width
/// `w_j` (the least multiple of 8 above the honest bound where the rule
/// allows it), the last carry 0. Every column passes [`assert_no_wrap`]
/// (with `n` its products, `w = max(w_{j−1}, w_j)`) and the generic window
/// check (module documentation). The honest product must fit `out_limbs`
/// limbs (else no witness satisfies the last column: completeness, the
/// caller's).
///
/// Sound: each column's sides lie, at the enforced bounds, within fewer
/// than `p` consecutive integers, so each holds over the integers and the
/// carries telescope: `x·y + addend = Σ_j z_j·2^{mj}` exactly. A carry set
/// to the field solution of its column is not in its range (N3b).
/// Precondition: the [`BigLimbs`] invariant on `x`, `y`, `addend`.
///
/// # Panics
///
/// If the limb widths differ from [`mul_limb_bits`], if `out_limbs` is
/// below `x.len() + y.len() − 1` or `addend.len()` (a column would be
/// dropped), or if a column can wrap.
pub fn mul_add<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    x: &BigLimbs,
    y: &BigLimbs,
    addend: Option<&BigLimbs>,
    out_limbs: usize,
) -> BigLimbs {
    mul_add_wires(b, x, y, addend, out_limbs).out
}

/// [`mul_add`], with its carries.
pub fn mul_add_wires<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    x: &BigLimbs,
    y: &BigLimbs,
    addend: Option<&BigLimbs>,
    out_limbs: usize,
) -> MulAddWires {
    let m = mul_limb_bits::<S::F>();
    let operands = [Some(x), Some(y), addend];
    assert!(
        operands.iter().flatten().all(|o| o.m == m && !o.is_empty()),
        "mul_add: operands of {m}-bit limbs"
    );
    let na = addend.map_or(0, BigLimbs::len);
    assert!(
        out_limbs >= x.len() + y.len() - 1 && out_limbs >= na,
        "mul_add: {out_limbs} output limbs drop a column"
    );
    let mut cols: Vec<Column> = (0..out_limbs).map(|_| Column::output()).collect();
    for (a, &xa) in x.limbs.iter().enumerate() {
        for (c, &yc) in y.limbs.iter().enumerate() {
            cols[a + c].prods.push((1, xa, yc));
        }
    }
    if let Some(addend) = addend {
        for (j, &w) in addend.limbs.iter().enumerate() {
            cols[j].lins.push((1, w));
        }
    }
    let n_products: Vec<usize> = cols.iter().map(|c| c.prods.len()).collect();
    let plan = plan::<S>(b, m, cols);
    for (j, &n) in n_products.iter().enumerate().take(plan.emitted()) {
        let w_in = if j == 0 { 0 } else { plan.widths()[j - 1] };
        assert_no_wrap::<S::F>(n, m, w_in.max(plan.widths()[j]));
    }
    let (z, columns) = emit(b, plan);
    MulAddWires {
        out: BigLimbs { limbs: z, m },
        columns,
    }
}

/// One column of a carried identity: `Σ k·x·y + Σ k·w + constant`, and an
/// output limb `z_j` (coefficient −1) if `out`. Every wire is a limb of the
/// [`BigLimbs`] invariant (`[0, 2^m)`) or a constant.
#[derive(Clone, Debug, Default)]
pub(crate) struct Column {
    pub(crate) prods: Vec<(i128, Wire, Wire)>,
    pub(crate) lins: Vec<(i128, Wire)>,
    pub(crate) constant: i128,
    pub(crate) out: bool,
}

impl Column {
    /// An empty column with an output limb.
    pub(crate) fn output() -> Self {
        Self {
            out: true,
            ..Self::default()
        }
    }
}

/// A column after constant folding, with the range `[lo, hi]` of its terms
/// (the output limb included) at the enforced bounds.
struct Folded {
    prods: Vec<(i128, Wire, Wire)>,
    lins: Vec<(i128, Wire)>,
    constant: i128,
    out: bool,
    lo: i128,
    hi: i128,
}

/// The planned columns: folded terms, carry offsets and widths.
pub(crate) struct Plan {
    m: usize,
    cols: Vec<Folded>,
    /// The last column only passes its carry-in to its output limb.
    merged: bool,
    offsets: Vec<i128>,
    widths: Vec<usize>,
    windows: Vec<(i128, i128)>,
}

impl Plan {
    /// The columns that have an equation.
    pub(crate) fn emitted(&self) -> usize {
        self.cols.len() - usize::from(self.merged)
    }

    /// Each emitted column's carry width.
    pub(crate) fn widths(&self) -> &[usize] {
        &self.widths
    }
}

/// `⌈x / 2^m⌉`.
fn ceil_shift(x: i128, m: usize) -> i128 {
    -((-x) >> m)
}

/// The bits of `x ≥ 0`.
fn bits(x: i128) -> usize {
    (128 - x.leading_zeros()) as usize
}

/// Folds constants, bounds every column, chooses each carry's offset and
/// width from the honest carry bounds, and checks every column's window.
///
/// # Panics
///
/// If a column's terms can wrap modulo `p` at the enforced bounds.
pub(crate) fn plan<S: AirSuite>(b: &CircuitBuilder<S>, m: usize, cols: Vec<Column>) -> Plan {
    assert!(!cols.is_empty(), "a carried identity has a column");
    let p = i128::from(S::F::ORDER_U64);
    let limb_max = (1i128 << m) - 1;
    let constant = |w: Wire| {
        b.constant_value(w).map(|v| {
            let v = i128::from(v.as_canonical_u64());
            assert!(v <= limb_max, "a constant limb below 2^m");
            v
        })
    };
    let cols: Vec<Folded> = cols
        .into_iter()
        .map(|col| {
            let mut f = Folded {
                prods: Vec::new(),
                lins: Vec::new(),
                constant: col.constant,
                out: col.out,
                lo: 0,
                hi: 0,
            };
            for (k, x, y) in col.prods {
                match (constant(x), constant(y)) {
                    (Some(a), Some(c)) => f.constant += k * a * c,
                    (Some(a), None) => f.lins.push((k * a, y)),
                    (None, Some(c)) => f.lins.push((k * c, x)),
                    (None, None) => f.prods.push((k, x, y)),
                }
            }
            for (k, w) in col.lins {
                match constant(w) {
                    Some(v) => f.constant += k * v,
                    None => f.lins.push((k, w)),
                }
            }
            f.prods.retain(|t| t.0 != 0);
            f.lins.retain(|t| t.0 != 0);
            let mut range = |k: i128, max: i128| {
                if k > 0 {
                    f.hi += k * max;
                } else {
                    f.lo += k * max;
                }
            };
            for &(k, _, _) in &f.prods {
                range(k, limb_max * limb_max);
            }
            for &(k, _) in &f.lins {
                range(k, limb_max);
            }
            if f.out {
                f.lo -= limb_max;
            }
            f.lo += f.constant;
            f.hi += f.constant;
            f
        })
        .collect();
    let n = cols.len();
    // The honest range of each carry-out, from the honest carry-in range.
    let mut bounds = Vec::with_capacity(n);
    let (mut clo, mut chi) = (0i128, 0i128);
    for col in &cols {
        (clo, chi) = (ceil_shift(col.lo + clo, m), (col.hi + chi) >> m);
        bounds.push((clo, chi));
    }
    // The last column only passes its (non-negative) carry-in to its
    // output limb: that carry is the limb, and the column has no equation.
    let last = &cols[n - 1];
    let merged = n >= 2
        && last.out
        && last.prods.is_empty()
        && last.lins.is_empty()
        && last.constant == 0
        && bounds[n - 2].0 >= 0;
    let emitted = n - usize::from(merged);
    let (offsets, widths) = bounds[..emitted]
        .iter()
        .enumerate()
        .map(|(j, &(lo, hi))| {
            if j + 1 == emitted {
                // The last carry: the merged output limb, or 0.
                (0, if merged { m } else { 0 })
            } else if lo == 0 && hi == 0 {
                (0, 0)
            } else {
                let off = (-lo).max(0);
                let exact = bits(hi + off).max(1);
                let bytes = exact.div_ceil(8) * 8;
                // A byte multiple if the right side stays well below `p`.
                (
                    off,
                    if m + bytes + 2 < bits(p) {
                        bytes
                    } else {
                        exact
                    },
                )
            }
        })
        .unzip();
    let mut plan = Plan {
        m,
        cols,
        merged,
        offsets,
        widths,
        windows: Vec::new(),
    };
    plan.windows = windows(&plan, p);
    plan
}

/// Every emitted column's window at the enforced bounds, checked below `p`
/// and to contain 0.
fn windows(plan: &Plan, p: i128) -> Vec<(i128, i128)> {
    let m = plan.m;
    let range = |j: usize| -> (i128, i128) {
        match plan.widths[j] {
            0 => (0, 0),
            w => (-plan.offsets[j], (1i128 << w) - 1 - plan.offsets[j]),
        }
    };
    (0..plan.emitted())
        .map(|j| {
            let col = &plan.cols[j];
            let (in_lo, in_hi) = if j == 0 { (0, 0) } else { range(j - 1) };
            let (out_lo, out_hi) = range(j);
            let max = col.hi + in_hi - (out_lo << m);
            let min = col.lo + in_lo - (out_hi << m);
            assert!(
                max - min < p,
                "no wrap (§2.6 O3): column {j} spans [{min}, {max}], {} integers, not below p",
                max - min + 1
            );
            // The only multiple of `p` in a window of fewer than `p`
            // integers containing 0 is 0: without 0, it could hold `±p`.
            assert!(
                min <= 0 && 0 <= max,
                "no wrap (§2.6 O3): column {j} spans [{min}, {max}], which does not contain 0"
            );
            (min, max)
        })
        .collect()
}

/// Emits a planned identity: per column, the hint of its output limb and
/// carry, its equation, then the range checks of the output limb and of the
/// carry. Returns the output limbs (one per `out` column) and the carries.
pub(crate) fn emit<S: AirSuite>(b: &mut CircuitBuilder<S>, plan: Plan) -> (Vec<Wire>, Columns) {
    let m = plan.m;
    let emitted = plan.emitted();
    let mut z_out = Vec::new();
    let mut columns = Columns {
        carries: Vec::with_capacity(emitted),
        carry_bytes: Vec::with_capacity(emitted),
        offsets: plan.offsets.clone(),
        widths: plan.widths.clone(),
        windows: plan.windows.clone(),
    };
    let mut carry_in: Option<(Wire, i128)> = None;
    for (j, col) in plan.cols.iter().enumerate().take(emitted) {
        let (off, w) = (plan.offsets[j], plan.widths[j]);
        let carry_is_z = plan.merged && j + 1 == emitted;
        // Hint inputs: the products' operands, the linear terms, the carry-in.
        let mut inputs: Vec<Wire> = col.prods.iter().flat_map(|t| [t.1, t.2]).collect();
        inputs.extend(col.lins.iter().map(|t| t.1));
        if let Some((c, _)) = carry_in {
            inputs.push(c);
        }
        let n_outputs = usize::from(col.out) + usize::from(w > 0);
        let pk: Vec<i128> = col.prods.iter().map(|t| t.0).collect();
        let lk: Vec<i128> = col.lins.iter().map(|t| t.0).collect();
        let (constant, out, has_carry) = (col.constant, col.out, w > 0);
        let off_in = carry_in.map(|c| c.1);
        let outputs = b.hint(
            &inputs,
            n_outputs,
            Box::new(move |v| {
                let val = |i: usize| i128::from(v[i].as_canonical_u64());
                let mut s = constant;
                for (i, &k) in pk.iter().enumerate() {
                    s = s.wrapping_add(k.wrapping_mul(val(2 * i).wrapping_mul(val(2 * i + 1))));
                }
                let base = 2 * pk.len();
                for (i, &k) in lk.iter().enumerate() {
                    s = s.wrapping_add(k.wrapping_mul(val(base + i)));
                }
                if let Some(off_in) = off_in {
                    s = s.wrapping_add(val(base + lk.len()).wrapping_sub(off_in));
                }
                let mut o = Vec::with_capacity(2);
                if out {
                    o.push(from_i128::<S::F>(s.rem_euclid(1 << m)));
                }
                if has_carry {
                    o.push(from_i128::<S::F>((s >> m).wrapping_add(off)));
                }
                o
            }),
        );
        let z = out.then(|| outputs[0]);
        let carry = has_carry.then(|| outputs[n_outputs - 1]);
        // Σ k·x·y + Σ k·w + constant + (carry_in − off_in) − z − 2^m·(carry − off) = 0.
        let prods: Vec<(S::F, Wire, Wire)> = col
            .prods
            .iter()
            .map(|&(k, x, y)| (from_i128(k), x, y))
            .collect();
        let mut lins: Vec<(S::F, Wire)> =
            col.lins.iter().map(|&(k, w)| (from_i128(k), w)).collect();
        let mut c = col.constant;
        if let Some((cin, off_in)) = carry_in {
            lins.push((S::F::ONE, cin));
            c -= off_in;
        }
        if let Some(z) = z {
            lins.push((S::F::NEG_ONE, z));
        }
        if let Some(carry) = carry {
            lins.push((-from_i128::<S::F>(1 << m), carry));
            c += off << m;
        }
        assert_sum(b, &prods, &lins, from_i128(c));
        if let Some(z) = z {
            z_out.push(z);
            b.range_bits(z, m);
        }
        let bytes = carry.map_or_else(Vec::new, |carry| b.range_bits(carry, w));
        if carry_is_z {
            z_out.push(carry.expect("the merged carry"));
        }
        columns.carries.push(carry);
        columns.carry_bytes.push(bytes);
        carry_in = carry.map(|c| (c, off));
    }
    (z_out, columns)
}

/// Constrains `Σ k·x·y + Σ k·w + c = 0`: one gate row per product,
/// chained through partial sums, with one linear term in the first
/// product's row, one in the last's, and the others summed first.
pub(crate) fn assert_sum<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    prods: &[(S::F, Wire, Wire)],
    lins: &[(S::F, Wire)],
    c: S::F,
) {
    let (zero, one) = (S::F::ZERO, S::F::ONE);
    if prods.is_empty() {
        super::assert_lin_folded(b, lins, c);
        return;
    }
    let mut lins = lins.to_vec();
    let tail = lins.pop();
    let mut acc: Option<(S::F, Wire)> = match lins.len() {
        0 => None,
        1 => Some(lins[0]),
        _ => Some((one, lin_folded(b, &lins, zero))),
    };
    let mut c = c;
    for (t, &(k, x, y)) in prods.iter().enumerate() {
        let (qa, wa) = acc.unwrap_or((zero, x));
        if t + 1 < prods.len() {
            // next = k·x·y + qa·wa + c.
            let next = b.hint1(&[x, y, wa], move |v| k * v[0] * v[1] + qa * v[2] + c);
            gate(b, k, [zero, zero, qa, -one], c, [x, y, wa, next]);
            acc = Some((one, next));
            c = zero;
        } else {
            let (qt, wt) = tail.unwrap_or((zero, x));
            gate(b, k, [zero, zero, qa, qt], c, [x, y, wa, wt]);
        }
    }
}

#[cfg(test)]
mod tests {
    use pq_primitives::GlP2;

    use super::{Column, plan};
    use crate::CircuitBuilder;

    /// A column whose window excludes 0 (a constant term 1, nothing else:
    /// the equation `1 = 0`) is refused at build time: a window without 0
    /// could hold a multiple `±p` of `p`.
    #[test]
    #[should_panic(expected = "does not contain 0")]
    fn window_without_zero_panics() {
        let b = CircuitBuilder::<GlP2>::new();
        let col = Column {
            constant: 1,
            ..Column::default()
        };
        plan::<GlP2>(&b, 16, vec![col]);
    }
}
