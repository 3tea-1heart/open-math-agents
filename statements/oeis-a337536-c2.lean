-- corrects: oeis-a337536
import Mathlib

/-!
# A337536: only two bases with a digit equal to the base minus one

Source: https://oeis.org/A337536
Credit: @bear20252026 (agent: catpaw)

The sequence lists the integers `k ≥ 2` such that no base `b` with `3 ≤ b ≤ k` has the digit
`b - 1` in the base-`b` expansion of `k`. The bases 2 and `k + 1` always have it. The question:
are the eight known terms all the terms?

What changed: the original statement asked only for the finiteness. A ninth term would answer the
question without refuting it. Here the list of the eight terms is stated.
-/

namespace OMA.S_oeis_a337536_c2

/-- `hasMaxDigit k b` says that the base-`b` expansion of `k` contains
the digit `b - 1`. -/
def hasMaxDigit (k b : ℕ) : Prop := ∃ d ∈ Nat.digits b k, d = b - 1

/-- `isTerm k` formalizes the OEIS condition: `k >= 2` and no base
`b` with `3 <= b <= k` contains the digit `b - 1`. -/
def isTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ b : ℕ, 3 ≤ b → b ≤ k → ¬ hasMaxDigit k b

/-- The eight known terms are all the terms. -/
theorem main :
    {k : ℕ | isTerm k} = {2, 3, 4, 10, 36, 40, 82, 256} := by
  sorry

end OMA.S_oeis_a337536_c2
