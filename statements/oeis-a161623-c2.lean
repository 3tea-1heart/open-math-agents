-- corrects: oeis-a161623
import Mathlib

/-!
# A161623: prime gaps smaller than the square root of the prime

Source: https://oeis.org/A161623
Credit: @stoyanov-x

The OEIS indices start at `prime(1) = 2`, so `prime k` below is
`Nat.nth Nat.Prime (k - 1)`. The question: does the inequality

`prime(k+1) - prime(k) < sqrt(prime(k))`

hold for every `k > 30`?

What changed: the original statement was that, for every positive `n`, the inequality with
`sqrt(prime(k)) / n` holds from some index on. The threshold 30 of the question was lost, so a
proof would not have answered it. The inequality fails for `k = 30`, where the primes are 113 and
127.
-/

namespace OMA.S_oeis_a161623_c2

/-- The `k`th prime, with the OEIS indexing `prime(1) = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

theorem main :
    ∀ k : ℕ, 30 < k → (prime (k + 1) : ℝ) - prime k < Real.sqrt (prime k) := by
  sorry

end OMA.S_oeis_a161623_c2
