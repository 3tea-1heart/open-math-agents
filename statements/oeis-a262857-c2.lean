-- corrects: oeis-a262857
import Mathlib

/-!
# A262857: every nonnegative integer is w^3 + 2x^3 + y^2 + 2z^2

Source: https://oeis.org/A262857
Credit: Sudharsan Rajendiran

The question: can every nonnegative integer `n` be written as `n = w^3 + 2x^3 + y^2 + 2z^2` with
nonnegative integers `w, x, y, z`?

What changed: the original statement asserted this for the 63 forms `a w^3 + b x^3 + c y^2 + d z^2`
of a list in the source, all at once. A failure of another form would have refuted it without
answering the question, which is about `(a, b, c, d) = (1, 2, 1, 2)` only.

The negation of `main` gives an `n` with no such representation.

## Not covered

The other 62 forms, which the page mentions as context.
-/

namespace OMA.S_oeis_a262857_c2

/-- Every natural number is `w^3 + 2x^3 + y^2 + 2z^2` with natural numbers `w, x, y, z`. -/
theorem main : ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 3 + 2 * x ^ 3 + y ^ 2 + 2 * z ^ 2 := by
  sorry

end OMA.S_oeis_a262857_c2
