-- corrects: oeis-a159082
import Mathlib

/-!
# OEIS A159082: are there infinitely many positive integers `k` with `k^2 + 7!` prime?

Source: https://oeis.org/A159082
Credit: @unserus

"2) Sequence is conjectured to be infinite." The terms are the positive integers `k` such that
`k^2 + 7!` is prime (`7! = 5040`; first term `13`).

This version states that main question alone. The original statement also asks, in the same
theorem, for infinitely many prime terms and infinitely many square terms: those are separate
questions, not covered here.
-/

namespace OMA.S_oeis_a159082_c2

/-- Infinitely many positive integers `k` are such that `k^2 + 7!` is prime. -/
theorem main : {k : ℕ | 0 < k ∧ (k ^ 2 + Nat.factorial 7).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a159082_c2
