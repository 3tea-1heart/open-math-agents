-- corrects: mo-364141
import Mathlib

/-!
# The best constant in an integral inequality

Source: https://mathoverflow.net/questions/364141
Credit: @yhay81

The source asks for the smallest constant `C` such that, for every real continuous `f` on `[0,1]`,
`4 ∫_0^1 (∫_0^ρ r f(r) dr)^2 dρ/ρ + (∫_0^1 r f(r) dr)^2 ≤ C ∫_0^1 r f(r)^2 dr`.

The statement gives it exactly: the smallest constant exists and equals `4 / lam^2`, where `lam` is
the smallest positive solution of `x J_1(x) = 4 J_0(x)`. Here `J_0` and `J_1` are the Bessel
functions of the first kind, defined below by their power series. The last clause says that this
constant agrees, up to `10^(-15)`, with the number `1.0986702957852257` which the asker (Lira) gives
in the answer on the source page, with Lagrange multipliers named as the method of proof.

The former edition only stated that a constant which works for `f = 1` is at least `1`; it did not
state what the smallest constant is.
-/

namespace OMA.S_mo_364141_c2

/-- The Bessel function `J_0(x) = ∑ (-1)^k (x/2)^(2k) / (k!)^2`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * (x / 2) ^ (2 * k) / ((k.factorial : ℝ) * (k.factorial : ℝ))

/-- The Bessel function `J_1(x) = ∑ (-1)^k (x/2)^(2k+1) / (k! (k+1)!)`. -/
noncomputable def besselJ1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- `C` is admissible: the inequality of the source holds for all continuous `f` on `[0,1]`. -/
def Admissible (C : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    4 * (∫ ρ in (0 : ℝ)..1, (∫ r in (0 : ℝ)..ρ, r * f r) ^ 2 / ρ) +
      (∫ r in (0 : ℝ)..1, r * f r) ^ 2 ≤ C * ∫ r in (0 : ℝ)..1, r * f r ^ 2

theorem main : ∃ lam : ℝ,
    IsLeast {x : ℝ | 0 < x ∧ x * besselJ1 x = 4 * besselJ0 x} lam ∧
    IsLeast {C : ℝ | Admissible C} (4 / lam ^ 2) ∧
    |4 / lam ^ 2 - 1.0986702957852257| < 1 / 10 ^ 15 := by
  sorry

end OMA.S_mo_364141_c2
