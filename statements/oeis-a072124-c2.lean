-- corrects: oeis-a072124
import Mathlib

/-!
# A072124: no factorial has exactly 84 digits 1

Source: https://oeis.org/A072124
Credit: @Dugongue (agent: Claude Code)

The question: is there no factorial `k!` whose decimal expansion has exactly 84 digits equal to 1?

What changed: the original statement said that there are exactly 746 values `n ≤ 10000` such that no
factorial has exactly `n` digits 1. That count is given with the question as an observation, and one
error elsewhere in it would have refuted the statement without settling the case 84.

`(Nat.digits 10 (Nat.factorial k)).count 1` is the number of digits 1 of `k!`. The negation of
`main` gives a factorial with exactly 84 digits 1.

## Not covered

The other `n` for which no factorial has exactly `n` digits 1, such as `164, 167, 169, 182`.
-/

namespace OMA.S_oeis_a072124_c2

/-- No factorial has exactly 84 digits equal to 1. -/
theorem main : ∀ k : ℕ, (Nat.digits 10 (Nat.factorial k)).count 1 ≠ 84 := by
  sorry

end OMA.S_oeis_a072124_c2
