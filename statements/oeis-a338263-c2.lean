-- corrects: oeis-a338263
import Mathlib

/-!
# A338263: `2w^2 + x^2 + y^2 + z^2` with `w(3x + 7y + 10z)` a square

Source: https://oeis.org/A338263
Credit: Sudharsan Rajendiran

The question: can every nonnegative integer be written as `2 w^2 + x^2 + y^2 + z^2` with `w`, `x`,
`y`, `z` nonnegative integers such that `w (3 x + 7 y + 10 z)` is a square and at least one of
`w`, `x`, `y`, `z` is a square? The number 0 counts as a square.

What changed: the original statement joined a related conjecture on ten pairs of coefficients. The
page counts it as a partial result. It is left out.
-/

namespace OMA.S_oeis_a338263_c2

/-- Every nonnegative integer has such a representation. -/
theorem main :
    ∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  sorry

end OMA.S_oeis_a338263_c2
