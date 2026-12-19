//! Evaluation domains: multiplicative cosets `shift · H` of a two-adic
//! subgroup `H = ⟨ω⟩` of order `n = 2^log_n`, point `i` being `shift · ω^i`
//! (natural order, spec §12.3). The trace domain is the subgroup itself
//! (`shift = 1`); the LDE domain is a coset of a larger subgroup, shifted by
//! [`crate::ntt::default_shift`].

use p3_field::{ExtensionField, TwoAdicField};

/// The coset `shift · ⟨ω⟩`, `ω` of order `2^log_n`
/// (`F::two_adic_generator(log_n)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Coset<F> {
    log_n: usize,
    shift: F,
}

impl<F: TwoAdicField> Coset<F> {
    /// The coset `shift · ⟨ω⟩` of size `2^log_n`.
    ///
    /// # Panics
    ///
    /// If `log_n` exceeds `F`'s two-adicity or `shift` is zero (both fixed
    /// by the configuration, checked before any proof).
    pub fn new(log_n: usize, shift: F) -> Self {
        assert!(
            log_n <= F::TWO_ADICITY,
            "coset of size 2^{log_n} exceeds the two-adicity {}",
            F::TWO_ADICITY
        );
        assert!(!shift.is_zero(), "coset shift is zero");
        Self { log_n, shift }
    }

    /// The subgroup `⟨ω⟩` of size `2^log_n` (shift `1`).
    pub fn subgroup(log_n: usize) -> Self {
        Self::new(log_n, F::ONE)
    }

    /// `log2` of the size.
    pub fn log_n(&self) -> usize {
        self.log_n
    }

    /// The size `n = 2^log_n`.
    pub fn size(&self) -> usize {
        1 << self.log_n
    }

    /// The shift.
    pub fn shift(&self) -> F {
        self.shift
    }

    /// The subgroup's generator `ω` (of order `n`).
    pub fn generator(&self) -> F {
        F::two_adic_generator(self.log_n)
    }

    /// The points, in natural order: `shift · ω^i` at index `i`.
    pub fn elements(&self) -> Vec<F> {
        self.generator()
            .shifted_powers(self.shift)
            .take(self.size())
            .collect()
    }

    /// `y = x / shift`, the point `x` in the unshifted subgroup's frame.
    fn unshift<EF: ExtensionField<F>>(&self, x: EF) -> EF {
        x * self.shift.inverse()
    }

    /// The vanishing polynomial `Z(x) = (x / shift)^n − 1` at `x`: zero
    /// exactly on the coset.
    pub fn vanishing_at<EF: ExtensionField<F>>(&self, x: EF) -> EF {
        self.unshift(x).exp_power_of_2(self.log_n) - EF::ONE
    }

    /// Whether `x` is a point of the coset.
    pub fn contains<EF: ExtensionField<F>>(&self, x: EF) -> bool {
        self.vanishing_at(x).is_zero()
    }

    /// The Lagrange polynomial of the point `shift · w` (`w = ω^j`) at `x`:
    /// `L_j(x) = w · Z(x) / (n · (x / shift − w))`, and `1` at the point
    /// itself.
    fn lagrange_at<EF: ExtensionField<F>>(&self, x: EF, w: F) -> EF {
        let y = self.unshift(x);
        let d = y - EF::from(w);
        if d.is_zero() {
            return EF::ONE;
        }
        let z = y.exp_power_of_2(self.log_n) - EF::ONE;
        z * w * (d * F::from_usize(self.size())).inverse()
    }

    /// The first-row selector at `x`: the Lagrange polynomial of the first
    /// point `shift` (one there, zero at the other points).
    pub fn first_row_selector_at<EF: ExtensionField<F>>(&self, x: EF) -> EF {
        self.lagrange_at(x, F::ONE)
    }

    /// The last-row selector at `x`: the Lagrange polynomial of the last
    /// point `shift · ω^{n−1} = shift · ω^{−1}`.
    pub fn last_row_selector_at<EF: ExtensionField<F>>(&self, x: EF) -> EF {
        self.lagrange_at(x, self.generator().inverse())
    }
}
