-- corrects: mo-345785
import Mathlib

/-!
# The best lower bound for the volume of the intersection of two ℓ₁-balls

Source: https://mathoverflow.net/questions/345785
Credit: @yhay81

The source takes two balls in ℝⁿ in the ℓ₁ norm, with radius R and distance d, where R > d/2, and
asks whether there is a lower bound on the volume of their intersection.

This edition states the largest lower bound that depends only on n, R and d. Among all pairs of
centres a, b with ℓ₁-distance d, the intersection has least volume (2R - d)ⁿ / n!, and this least
value is attained by some pair.

The theorem of the former edition states only that the two balls contain the ball of radius
R - d/2 around the midpoint of the centres; it asserts nothing about volume. The lower bound here
is the volume of that midpoint ball. What is added is its value and the fact that it is attained,
for example when the centres differ only in one coordinate. For n ≥ 2 and other directions of
b - a the intersection can be larger; the exact volume for a given pair of centres is not treated.

Conventions. The distance of the balls is read as the ℓ₁-distance of their centres. The balls are
closed, and the volume is Lebesgue measure on Fin n → ℝ. The case n = 0 is excluded. The remark of
the source on the ℓ₂ norm is not treated.
-/

namespace OMA.S_mo_345785_c2

open MeasureTheory

/-- The ℓ₁-distance on ℝⁿ. -/
def l1Dist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, |x i - y i|

/-- The closed ℓ₁-ball with centre `a` and radius `R`. -/
def l1Ball {n : ℕ} (a : Fin n → ℝ) (R : ℝ) : Set (Fin n → ℝ) := {x | l1Dist x a ≤ R}

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ R d : ℝ, 0 ≤ d → d / 2 < R →
    IsLeast
      {v : ENNReal | ∃ a b : Fin n → ℝ, l1Dist a b = d ∧ v = volume (l1Ball a R ∩ l1Ball b R)}
      (ENNReal.ofReal ((2 * R - d) ^ n / (n.factorial : ℝ))) := by
  sorry

end OMA.S_mo_345785_c2
