//! The canonical decomposition of an element (spec §2.6 O1).

use std::ops::Deref;

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use super::RangedLimbs;
use super::{
    GOLDILOCKS_ORDER, KOALABEAR_ORDER, assert_lin_folded, byte_terms, bytes_below, gate,
    lin_folded, mul_limb_bits, pow2,
};
use crate::{CircuitBuilder, Wire};

/// The number of canonical limbs of an element: 4 of `m` bits (16 on
/// Goldilocks, 8 on KoalaBear; [`mul_limb_bits`]).
///
/// [`mul_limb_bits`]: super::mul_limb_bits
pub const CANONICAL_LIMBS: usize = 4;

/// An element with its canonical limbs ([`canonical_limbs`]): the only
/// constructor, so the limbs are those of this element. Dereferences to the
/// limbs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalLimbs {
    elem: Wire,
    limbs: RangedLimbs,
}

impl CanonicalLimbs {
    /// The element.
    pub fn elem(&self) -> Wire {
        self.elem
    }

    /// Its [`CANONICAL_LIMBS`] limbs, each below `2^m`.
    pub fn ranged(&self) -> &RangedLimbs {
        &self.limbs
    }
}

impl Deref for CanonicalLimbs {
    type Target = [Wire];

    fn deref(&self) -> &[Wire] {
        &self.limbs
    }
}

/// The elements of a digest with their canonical limbs: the precondition
/// of [`digest_lt_bit_canonical`] (limbs that are the `canonical_limbs` of
/// the same elements) as a type. Built by [`canonical_digest`], or
/// collected from [`CanonicalLimbs`]. Dereferences to the elements'
/// [`CanonicalLimbs`].
///
/// [`digest_lt_bit_canonical`]: super::digest_lt_bit_canonical
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalDigest(Vec<CanonicalLimbs>);

impl CanonicalDigest {
    /// The elements, in order.
    pub fn elems(&self) -> Vec<Wire> {
        self.0.iter().map(CanonicalLimbs::elem).collect()
    }
}

impl FromIterator<CanonicalLimbs> for CanonicalDigest {
    fn from_iter<I: IntoIterator<Item = CanonicalLimbs>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

impl Deref for CanonicalDigest {
    type Target = [CanonicalLimbs];

    fn deref(&self) -> &[CanonicalLimbs] {
        &self.0
    }
}

/// The `m`-bit limbs of the canonical integer `[x] ∈ [0, p)` of `x`, little-
/// endian ([`CANONICAL_LIMBS`] of [`mul_limb_bits`] bits), proven canonical
/// (spec §2.6 O1): a range check of the limbs alone would let a prover
/// read `x` as `[x] + p` wherever that fits the limbs.
///
/// **Goldilocks** (`m = 16`, `p − 1 = (2^32 − 1)·2^32`): limbs `x_0..x_3`
/// (`range_bits` 16 each), `lo = x_0 + 2^16·x_1`, `hi = x_2 + 2^16·x_3`,
/// `x = lo + 2^32·hi`, and `hi = 2^32 − 1 ⇒ lo = 0` by an inverse: with
/// `δ = hi − (2^32 − 1)` and a hinted `inv`, `t = δ·inv` and
/// `lo·(t − 1) = 0`. *Sound*: the limbs make `X = lo + 2^32·hi < 2^64`
/// an integer with `X ≡ x`, so `X ∈ {[x], [x] + p}` (`< 2·p`); `X ≥ p`
/// iff `hi = 2^32 − 1` and `lo ≥ 1`, and then `δ = 0`, `t = 0`, and
/// `lo·(t − 1) = −lo ≠ 0` (`lo < 2^32 < p`): rejected whatever `inv`.
/// *Complete*: for `hi ≠ 2^32 − 1`, `inv = δ^{-1}` gives `t = 1`.
///
/// **KoalaBear** (`m = 8`, `p − 1 = 0x7f00_0000`): bytes `x_0..x_3`, every
/// byte checked and `x_3 < 2^7` (as `range_bits(x, 31)` would, were
/// `2^31 < p`), `x = Σ_j x_j·2^{8j}`,
/// `lo24 = x − 2^24·x_3`, and `x_3 = 0x7f ⇒ lo24 = 0` by the same inverse
/// on `δ = x_3 − 0x7f`. *Sound*: `X = Σ x_j·2^{8j} < 2^31 < 2p`, `X ≡ x`,
/// and `X ≤ 0x7f00_0000 = p − 1` since `x_3 ≤ 0x7f` and `x_3 = 0x7f`
/// forces the low 24 bits to 0. This is the spec's `hi16 ≤ 0x7f00` and
/// `hi16 = 0x7f00 ⇒ lo16 = 0` (both say `X ≤ 0x7f00_0000`), on bytes.
///
/// Gate rows: 17 (Goldilocks), 11 (KoalaBear).
///
/// # Panics
///
/// For a field other than Goldilocks and KoalaBear: each decomposition's
/// soundness rests on its field's exact `p − 1` (checked when the circuit
/// is built, in every build profile; free at proving time).
///
/// [`mul_limb_bits`]: super::mul_limb_bits
pub fn canonical_limbs<S: AirSuite>(b: &mut CircuitBuilder<S>, x: Wire) -> CanonicalLimbs {
    let limbs = match S::F::ORDER_U64 {
        GOLDILOCKS_ORDER => canonical_goldilocks(b, x),
        KOALABEAR_ORDER => canonical_koalabear(b, x),
        p => panic!("canonical_limbs: no canonical decomposition for p = {p:#x}"),
    };
    CanonicalLimbs {
        elem: x,
        limbs: RangedLimbs::proven(limbs, mul_limb_bits::<S::F>()),
    }
}

/// The canonical limbs of every element of `a` ([`canonical_limbs`]).
pub fn canonical_digest<S: AirSuite>(b: &mut CircuitBuilder<S>, a: &[Wire]) -> CanonicalDigest {
    a.iter().map(|&x| canonical_limbs(b, x)).collect()
}

/// `lo·(δ·inv − 1) = 0` with `δ = top − k` and `inv` hinted: `top = k ⇒
/// lo = 0`. Two gates: `t = top·inv − k·inv` (`t` a hint) and
/// `lo·t − lo = 0`.
fn zero_if_equal<S: AirSuite>(b: &mut CircuitBuilder<S>, top: Wire, k: S::F, lo: Wire) {
    let inv = b.hint1(&[top], move |v| {
        (v[0] - k).try_inverse().unwrap_or(S::F::ZERO)
    });
    let t = b.hint1(&[top, inv], move |v| (v[0] - k) * v[1]);
    let (zero, one) = (S::F::ZERO, S::F::ONE);
    // top·inv − k·inv − t = 0.
    gate(b, one, [zero, -k, -one, zero], zero, [top, inv, t, t]);
    // lo·t − lo = 0.
    gate(b, one, [-one, zero, zero, zero], zero, [lo, t, lo, lo]);
}

fn canonical_goldilocks<S: AirSuite>(b: &mut CircuitBuilder<S>, x: Wire) -> Vec<Wire> {
    assert_eq!(S::F::ORDER_U64, GOLDILOCKS_ORDER);
    let m = mul_limb_bits::<S::F>();
    assert_eq!(m, 16);
    let limbs = b.hint(
        &[x],
        CANONICAL_LIMBS,
        Box::new(move |v| {
            let x = v[0].as_canonical_u64();
            (0..CANONICAL_LIMBS)
                .map(|j| S::F::from_u64((x >> (m * j)) & 0xffff))
                .collect()
        }),
    );
    for &limb in &limbs {
        b.range_bits(limb, m);
    }
    let lo = lin_folded(b, &[(S::F::ONE, limbs[0]), (pow2(m), limbs[1])], S::F::ZERO);
    let hi = lin_folded(b, &[(S::F::ONE, limbs[2]), (pow2(m), limbs[3])], S::F::ZERO);
    assert_lin_folded(
        b,
        &[(S::F::ONE, lo), (pow2(32), hi), (S::F::NEG_ONE, x)],
        S::F::ZERO,
    );
    zero_if_equal(b, hi, S::F::from_u64(u64::from(u32::MAX)), lo);
    limbs
}

fn canonical_koalabear<S: AirSuite>(b: &mut CircuitBuilder<S>, x: Wire) -> Vec<Wire> {
    assert_eq!(S::F::ORDER_U64, KOALABEAR_ORDER);
    assert_eq!(mul_limb_bits::<S::F>(), 8);
    // `range_bits(x, 31)` with `2^31 > p`: the bytes' sum is below
    // `2^31 < 2p`, an integer `X ≡ x` in `{[x], [x] + p}`.
    let bytes = bytes_below(b, &[x], 31, |v| v[0]);
    assert_eq!(bytes.len(), CANONICAL_LIMBS);
    let mut terms = byte_terms(&bytes, S::F::ONE);
    terms.push((S::F::NEG_ONE, x));
    assert_lin_folded(b, &terms, S::F::ZERO);
    let lo24 = lin_folded(
        b,
        &[(S::F::ONE, x), (-pow2::<S::F>(24), bytes[3])],
        S::F::ZERO,
    );
    zero_if_equal(b, bytes[3], S::F::from_u64(0x7f), lo24);
    bytes
}
