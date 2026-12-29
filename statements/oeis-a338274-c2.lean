-- corrects: oeis-a338274
import Mathlib

/-!
# A338274: Goldbach decompositions with a small half-gap

Source: https://oeis.org/A338274
Credit: @yuka30240

The question: for every `n > 1353559`, can `2 n` be written as `(n - d) + (n + d)` with `n - d`
and `n + d` both prime and `0 ≤ d < √(2 n - 1)`?

What changed: the original statement joined a claim on the record values of the number of
decompositions, which the page does not ask. It is left out.

`a n` counts the admissible `d`. For `d > n` the truncated difference `n - d` is 0, which is not
prime.
-/

namespace OMA.S_oeis_a338274_c2

/-- Count each unordered pair once by its nonnegative half-gap `d`.
The strict square bound excludes equality even when `2 * n - 1` is a square. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range ((2 * n - 1).sqrt + 1)).filter fun d =>
    d ^ 2 < 2 * n - 1 ∧ (n - d).Prime ∧ (n + d).Prime).card

/-- Every `n > 1353559` has such a decomposition. -/
theorem main :
    ∀ n : ℕ, 1353559 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a338274_c2
