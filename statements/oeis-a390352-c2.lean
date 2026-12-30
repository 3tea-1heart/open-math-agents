-- corrects: oeis-a390352
import Mathlib

/-!
# A390352: odd ratios of two sums of three consecutive primes

Source: https://oeis.org/A390352
Credit: @max-otc

Let `p_j` be the `j`-th prime. The question: for every `n ≥ 1`, are there positive integers `m`
and `k` with `(2 * n - 1) * (p_m + p_(m+1) + p_(m+2)) = p_k + p_(k+1) + p_(k+2)`?

What changed: the original statement was a much more general conjecture on the ratios of sums of
`m` consecutive primes, for every `m > 1`. Here only the question of the page is stated.

`sum3 j` is the sum of the three consecutive primes that start at the prime with index `j` counted
from 0, so `j ≥ 0` here corresponds to an index at least 1 on the page.
-/

namespace OMA.S_oeis_a390352_c2

/-- The sum of three consecutive primes, the first one with index `j` counted from 0. -/
noncomputable def sum3 (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime j + Nat.nth Nat.Prime (j + 1) + Nat.nth Nat.Prime (j + 2)

/-- Every odd positive integer is a ratio of two sums of three consecutive primes. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m k : ℕ, (2 * n - 1) * sum3 m = sum3 k := by
  sorry

end OMA.S_oeis_a390352_c2
