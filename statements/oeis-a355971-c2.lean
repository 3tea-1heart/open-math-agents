-- corrects: oeis-a355971
import Mathlib

/-!
# A355971: cross-ratio of four consecutive primes

Source: https://oeis.org/A355971
Credit: Sudharsan Rajendiran

The cross-ratio of the consecutive primes `p n, p (n + 1), p (n + 2), p (n + 3)` is `((p n - p (n
+ 2)) / (p n - p (n + 3))) * ((p (n + 1) - p (n + 3)) / (p (n + 1) - p (n +
2)))`. The question: does every integer `m ≥ 2` occur as the value of this cross-ratio?

What changed: the original statement asked only that the numerator be equal to `m`. The question
is about the cross-ratio itself, so the denominator must be 1.

`p n` is the `n`-th prime with `p 1 = 2`, and the cross-ratio is computed in `ℚ`.
-/

namespace OMA.S_oeis_a355971_c2

/-- The n-th prime for `n ≥ 1` (`p 1 = 2`). -/
noncomputable def p (n : ℕ) : ℚ :=
  (Nat.nth Nat.Prime (n - 1) : ℚ)

/-- The cross-ratio of the primes `p n, p (n+1), p (n+2), p (n+3)`. -/
noncomputable def cr (n : ℕ) : ℚ :=
  ((p n - p (n + 2)) / (p n - p (n + 3))) * ((p (n + 1) - p (n + 3)) / (p (n + 1) - p (n + 2)))

/-- Every integer `m ≥ 2` is the cross-ratio of four consecutive primes. -/
theorem main :
    ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ cr n = (m : ℚ) := by
  sorry

end OMA.S_oeis_a355971_c2
