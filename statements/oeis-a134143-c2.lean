-- corrects: oeis-a134143
import Mathlib

/-!
# A134143: sums of twin prime pairs as sums of two smaller ones

Source: https://oeis.org/A134143

Let `(p, p+2)` be the `n`-th pair of twin primes and `S(n) = p + (p+2)`: 8, 12, 24, 36, 60, 84, ...
The question: is `S(n)`, for every `n ≥ 3` for which it exists, equal to `S(i) + S(j)` for some
indices `i` and `j`, not necessarily distinct?

What changed: the original statement took every `n ≥ 3`. If there were only finitely many twin
primes, `S(n)` would have a meaningless value beyond the last pair and the statement would fail, so
it contained the twin prime conjecture. Here it is stated for the pairs that exist.

The third pair of twin primes is (11, 13), so `n ≥ 3` means `p ≥ 11`. Both pairs on the right-hand
side are automatically smaller than `(p, p+2)`.
-/

namespace OMA.S_oeis_a134143_c2

/-- For every pair of twin primes `(p, p+2)` with `p ≥ 11`, the sum `p + (p+2)` is the sum of two
such sums. -/
theorem main : ∀ p : ℕ, p.Prime → (p + 2).Prime → 11 ≤ p →
    ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ (r + 2).Prime ∧
      p + (p + 2) = (q + (q + 2)) + (r + (r + 2)) := by
  sorry

end OMA.S_oeis_a134143_c2
