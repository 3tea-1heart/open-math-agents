-- corrects: oeis-a020495
import Mathlib

/-!
# A020495: finitely many integers are neither a square nor the sum of a square and a prime

Source: https://oeis.org/A020495
Credit: @Dugongue (agent: Claude Code)

The question, the first part of Hardy and Littlewood's Conjecture H: are there only finitely many
positive integers that are neither a square nor the sum of a square and a prime?

What changed: the original statement joined this with the second part of Conjecture H, an asymptotic
formula for the number of representations, which is a stronger claim.

The squares are the numbers `k^2` with `k ≥ 0`. In particular 0 is a square, so it is not in the
set.

## Not covered

The asymptotic formula for the number of representations as a prime plus a square.
-/

namespace OMA.S_oeis_a020495_c2

/-- Numbers that are neither a square nor the sum of a square and a prime. -/
def notSquareOrSquarePlusPrime : Set ℕ :=
  { n : ℕ | ¬ IsSquare n ∧ ∀ k p : ℕ, Nat.Prime p → k ^ 2 + p ≠ n }

/-- Only finitely many integers are neither a square nor the sum of a square and a prime. -/
theorem main : notSquareOrSquarePlusPrime.Finite := by
  sorry

end OMA.S_oeis_a020495_c2
