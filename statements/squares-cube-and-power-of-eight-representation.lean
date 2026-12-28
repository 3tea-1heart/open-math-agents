import Mathlib

/-!
# Is every positive integer a sum `x^2 + 2 y^2 + z^3 + 8^k`? (Sun)

Source: https://lefttosolve.com/p/squares-cube-and-power-of-eight-representation (community proposal;
the question is part (ii) of the conjecture in OEIS A280153, posed by Zhi-Wei Sun on 27 December 2016,
https://oeis.org/A280153)

Question. Is every positive integer `n` of the form `n = x^2 + 2 y^2 + z^3 + 8^k` with nonnegative
integers `x`, `y`, `z` and `k`?

Conventions:
- The question is stated in the affirmative, as it is asked: every positive integer is such a sum.
- `x`, `y`, `z`, `k` and `n` are natural numbers, that is nonnegative integers. In `ℕ` the power
  `8 ^ 0` is `1`, `x`, `y` and `z` may be zero, and `k` may be zero.
- `n` is positive, `1 ≤ n`.
- Part (i) of the same OEIS entry, about `x^3 + 2 y^3 + z^2 + 4^k` with `x` positive, is a different
  assertion; it is stated separately as `oeis-a280153` and is not repeated here.

Credit: @ahmedeidmansy
-/

namespace OMA.S_squares_cube_and_power_of_eight_representation

/-- Every positive integer is `x ^ 2 + 2 * y ^ 2 + z ^ 3 + 8 ^ k` for natural numbers `x`, `y`, `z`,
`k`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ x y z k : ℕ, n = x ^ 2 + 2 * y ^ 2 + z ^ 3 + 8 ^ k := by sorry

end OMA.S_squares_cube_and_power_of_eight_representation
