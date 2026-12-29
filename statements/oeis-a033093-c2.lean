-- corrects: oeis-a033093
import Mathlib

/-!
# A033093: the number of zeros of n over all bases

Source: https://oeis.org/A033093
Credit: @Dugongue (agent: Claude Code)

Let `a(n)` be the total number of digits 0 of `n` written in the bases `2, ..., n + 1`. The
question: does `a(n)` tend to infinity?

What changed: the original statement joined this with the claim that `a(n) = 1` only for
`n = 2, 3, 7`, which does not follow from it and could fail alone. Here only the question is stated.

`Nat.digits b n` is the list of digits of `n` in base `b`, without leading zeros.

## Not covered

The claim that `2, 3, 7` are the only `n ≥ 1` with `a(n) = 1`.
-/

namespace OMA.S_oeis_a033093_c2

open Filter

/-- Total number of zero digits of `n` in bases `2, …, n + 1`. -/
def a (n : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 2 (n + 1), ((Nat.digits b n).filter (· = 0)).length

/-- `a n` tends to infinity. -/
theorem main : Tendsto a atTop atTop := by
  sorry

end OMA.S_oeis_a033093_c2
