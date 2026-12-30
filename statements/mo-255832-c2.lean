-- corrects: mo-255832
import Mathlib

/-!
# Brun's subtractive algorithm on the three real roots of `x³ + ax + b`

Source: https://mathoverflow.net/questions/255832
Credit: @yhay81

The question studies Brun's algorithm `(x, y, z) ↦ sort(x - y, y, z)` and calls an orbit periodic
when a later triple is proportional to an earlier one. One of its explicit questions is: if
`r₁, r₂, r₃` are three real roots of a polynomial `x³ + ax + b`, does the algorithm started at
`(r₁, r₂, r₃)` always give a periodic sequence?

The theorem answers this for all rational `a, b`, with the roots listed with multiplicity in
decreasing order: the orbit is periodic exactly when `b = 0`, or when all three roots are rational
and the middle one is positive. So the answer is no; for instance the orbit is not periodic when
the polynomial is irreducible over `ℚ`.

Conventions. The coefficients are taken rational; the source does not say this explicitly.
Periodic means that `T^n v = c • T^m v` for some `m < n` and some real `c ≠ 0`, so a preperiod is
allowed and a triple fixed by the map counts as periodic. The polynomial has no `x²` term, so the
roots sum to `0` and, unless all are `0`, the smallest root is negative; the map is applied to such
triples as the source writes it.

Not treated: the general question which triples have closed orbits, and the question whether the
orbit of `(n^(2/3), n^(1/3), 1)` is periodic. The former edition stated only the example
`(∛4, ∛2, 1)` that the source already reports.
-/

namespace OMA.S_mo_255832_c2

/-- One step of Brun's algorithm: replace `x` by `x - y` and sort the triple decreasingly
(the entries are the maximum, the remaining middle entry, and the minimum). -/
noncomputable def brun (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max (v.1 - v.2.1) (max v.2.1 v.2.2),
    (v.1 - v.2.1) + v.2.1 + v.2.2 - max (v.1 - v.2.1) (max v.2.1 v.2.2) -
      min (v.1 - v.2.1) (min v.2.1 v.2.2),
    min (v.1 - v.2.1) (min v.2.1 v.2.2))

/-- Some later iterate is proportional to an earlier one. -/
def EventuallyPeriodic (v : ℝ × ℝ × ℝ) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : ℝ, c ≠ 0 ∧ brun^[n] v = c • brun^[m] v

theorem main : ∀ (a b : ℚ) (r₁ r₂ r₃ : ℝ), r₂ ≤ r₁ → r₃ ≤ r₂ →
    (∀ x : ℝ, x ^ 3 + a * x + b = (x - r₁) * (x - r₂) * (x - r₃)) →
    (EventuallyPeriodic (r₁, r₂, r₃) ↔
      b = 0 ∨ (0 < r₂ ∧ ∃ p q s : ℚ, r₁ = p ∧ r₂ = q ∧ r₃ = s)) := by
  sorry

end OMA.S_mo_255832_c2
