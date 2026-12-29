-- corrects: mo-405068
import Mathlib

/-!
# Weierstrass division in the ring of power series in several variables over the p-adic integers

Source: https://mathoverflow.net/questions/405068
Credit: @yhay81

The source recalls the division theorem in `ℤ_p[[T]]`: if `f = a_0 + a_1 T + ...` with `a_i ∈ pℤ_p` for `i < n` and
`a_n ∉ pℤ_p`, then every `g` is uniquely `q f + r` with `r` a polynomial of degree at most `n - 1`. It asks whether
there is an appropriate formulation of something like this for `S = ℤ_p[[T_1, ..., T_m]]`.

The former edition treats only an `f` whose constant coefficient is a unit (the case `n = 0`), where the remainder is
zero. This edition states division for every `n`, in the form of the Weierstrass division theorem. Fix one of the
variables, `T_j` (so `m ≥ 1`).

* The hypothesis of the source is put on the series `a_0 + a_1 T_j + ...` obtained from `f` by setting all variables
  other than `T_j` to zero (`IsRegularIn`).
* The remainder is a polynomial in `T_j` of degree less than `n` whose coefficients are power series in the other
  variables: no monomial of `r` has an exponent of `T_j` that is at least `n` (`DegreeInLT`).

First part of `main`: for such `f` every `g` is `q f + r` for exactly one pair `(q, r)`.
Second part: in one variable the hypothesis holds for some `n` exactly when `p` does not divide `f`. In several
variables it can fail for such an `f` (example: `T_1 T_2`), but every `f` not divisible by `p` satisfies it, for some
`n`, after a `ℤ_p`-algebra automorphism of `S`.

For `m = 1` the first part is the theorem recalled in the source. The source does not fix a formulation for `m > 1`;
the one above is the choice made here. No originality is claimed for the result.
-/

namespace OMA.S_mo_405068_c2

/-- Put all variables other than `T_j` equal to zero in `f`. The resulting series `a_0 + a_1 T_j + ...` has
`a_i ∈ pℤ_p` for `i < n` and `a_n ∉ pℤ_p`. -/
def IsRegularIn {p m : ℕ} [Fact p.Prime] (j : Fin m) (n : ℕ) (f : MvPowerSeries (Fin m) ℤ_[p]) : Prop :=
  (∀ i < n, (p : ℤ_[p]) ∣ MvPowerSeries.coeff (Finsupp.single j i) f) ∧
    ¬ (p : ℤ_[p]) ∣ MvPowerSeries.coeff (Finsupp.single j n) f

/-- `r` is a polynomial in `T_j` of degree less than `n`, with coefficients power series in the other variables. -/
def DegreeInLT {p m : ℕ} [Fact p.Prime] (j : Fin m) (n : ℕ) (r : MvPowerSeries (Fin m) ℤ_[p]) : Prop :=
  ∀ e : Fin m →₀ ℕ, n ≤ e j → MvPowerSeries.coeff e r = 0

theorem main : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin m),
    (∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℤ_[p]), IsRegularIn j n f →
      ∀ g : MvPowerSeries (Fin m) ℤ_[p],
        ∃! qr : MvPowerSeries (Fin m) ℤ_[p] × MvPowerSeries (Fin m) ℤ_[p],
          g = qr.1 * f + qr.2 ∧ DegreeInLT j n qr.2) ∧
    (∀ f : MvPowerSeries (Fin m) ℤ_[p], ¬ MvPowerSeries.C (p : ℤ_[p]) ∣ f →
      ∃ (φ : MvPowerSeries (Fin m) ℤ_[p] ≃ₐ[ℤ_[p]] MvPowerSeries (Fin m) ℤ_[p]) (n : ℕ),
        IsRegularIn j n (φ f)) := by
  sorry

end OMA.S_mo_405068_c2
