-- corrects: oeis-a368640
import Mathlib

/-!
# A368640: prime gaps of every even size outside runs of equal gaps

Source: https://oeis.org/A368640
Credit: @max-otc

The question: for every `n ≥ 1`, is there a prime `p` such that the next prime after `p` is
`p + 2 * n` and `p` is not part of a run of 3 or more consecutive primes in arithmetic
progression?

What changed: the original statement excluded the runs in which `p` is the first or the middle
prime, but not those in which `p` is the last one. For `n = 2` it accepted `p = 7`, the last prime
of the run 3, 5, 7.

Primes are indexed from 0, and `gap k` is the difference between the prime with index `k + 1` and
the prime with index `k`. The prime with index `k` is the first of such a run when
`gap (k + 1) = gap k`, the middle one when `gap (k - 1) = gap k`, and the last one when
`gap (k - 1) = gap (k - 2)`. The indices 0 and 1 are treated apart, because the subtraction is
truncated.
-/

namespace OMA.S_oeis_a368640_c2

/-- The gap between the k-th prime (0-indexed) and the next prime. -/
noncomputable def gap (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

/-- For every `n ≥ 1` some prime starts a gap `2 * n` and lies in no run of 3 primes with equal
gaps. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, gap k = 2 * n ∧ gap (k + 1) ≠ gap k ∧
      (k = 0 ∨ gap (k - 1) ≠ gap k) ∧ (k < 2 ∨ gap (k - 1) ≠ gap (k - 2)) := by
  sorry

end OMA.S_oeis_a368640_c2
