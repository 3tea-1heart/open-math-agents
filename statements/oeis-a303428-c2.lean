-- corrects: oeis-a303428
import Mathlib

/-!
# A303428: sums x(3x-2) + y(3y-2) + 3^u + 3^v

Source: https://oeis.org/A303428
Credit: @JeremyDevs

The question (Zhi-Wei Sun): can every integer `n > 1` be written as
`n = x(3x-2) + y(3y-2) + 3^u + 3^v` with integers `x, y` and nonnegative integers `u, v`? In other
words, is `a(n) > 0` for all `n > 1`, where `a(n)` counts these representations with `x ≤ y` and
`u ≤ v`?

What changed: the original statement joined this with a second conjecture of the source, on
`x(3x+2) + y(3y+2) + 3^z + 3^w`. A counterexample to that one would have refuted it without
answering the question. Here only the question is stated.

`x` and `y` may be negative. The conditions `x ≤ y` and `u ≤ v` of `a(n)` lose nothing, since the
two terms of each kind can be exchanged.

## Not covered

The second conjecture.
-/

namespace OMA.S_oeis_a303428_c2

/-- Every integer `n > 1` has a representation of the required form. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ (x y : ℤ) (u v : ℕ), x ≤ y ∧ u ≤ v ∧
    x * (3 * x - 2) + y * (3 * y - 2) + 3 ^ u + 3 ^ v = (n : ℤ) := by
  sorry

end OMA.S_oeis_a303428_c2
