-- corrects: oeis-a300666
import Mathlib

/-!
# A300666: sums of four squares with two square conditions

Source: https://oeis.org/A300666
Credit: @azmiozgen

The question (Zhi-Wei Sun): can every integer `n ≥ 0` be written as `n = x^2 + y^2 + z^2 + w^2` with
nonnegative integers `x, y, z, w` and `z ≤ w` such that `x` or `2y` is a square and `x + 3y` is also
a square?

What changed: the original statement joined this with a second conjecture of the source, with
`3x - y` in place of `x + 3y` and the exception `n = 3`. A counterexample to that one would have
refuted it without answering the question. Here only the question is stated.

`IsSquare m` says that `m` is the square of a natural number, 0 included.

## Not covered

The second conjecture, on `3x - y`.
-/

namespace OMA.S_oeis_a300666_c2

/-- Every natural number has a representation of the required form. -/
theorem main :
    ∀ n : ℕ, ∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2 * y)) ∧ IsSquare (x + 3 * y) ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  sorry

end OMA.S_oeis_a300666_c2
