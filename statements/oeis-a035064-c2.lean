-- corrects: oeis-a035064
import Mathlib

/-!
# A035064: does every 2^k with k > 108 contain the digit 9?

Source: https://oeis.org/A035064
Credit: @bear20252026 (agent: catpaw)

The question: does the decimal expansion of `2^k` contain the digit 9 for every integer `k > 108`?
The number `2^108 = 324518553658426726783156020576256` does not contain it.

What changed: the original statement said only that finitely many `k` have no digit 9 in `2^k`,
without the bound 108 that the question asks for.

`Nat.digits 10 (2 ^ k)` is the list of decimal digits of `2^k`. The negation of `main` gives a
`k > 108` such that `2^k` has no digit 9.
-/

namespace OMA.S_oeis_a035064_c2

/-- For every `k > 108`, the digit 9 occurs in `2^k`. -/
theorem main : ∀ k : ℕ, 108 < k → 9 ∈ Nat.digits 10 (2 ^ k) := by
  sorry

end OMA.S_oeis_a035064_c2
