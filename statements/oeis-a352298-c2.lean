-- corrects: oeis-a352298
import Mathlib

/-!
# A352298: largest number with exactly `n` representations as a sum of two primes

Source: https://oeis.org/A352298
Credit: @bear20252026 (agent: catpaw)

A way of writing `m` is an unordered pair of primes `p ≤ q` with `p + q = m` (`p = q` is allowed).
The question: for every `n > 1`, is there a largest integer that can be written in exactly `n`
ways?

What changed: the original statement said only that some integer has exactly `n` representations.
The existence of a largest one is what is asked.

`primeWays m` counts the smaller prime `p ≤ m / 2` of each pair.
-/

namespace OMA.S_oeis_a352298_c2

/-- The number of unordered pairs of primes with sum `m`. -/
def primeWays (m : ℕ) : ℕ :=
  ((Finset.range (m / 2 + 1)).filter fun p => p.Prime ∧ (m - p).Prime).card

/-- For every `n ≥ 2` there is a largest integer with exactly `n` representations. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, IsGreatest {k : ℕ | primeWays k = n} m := by
  sorry

end OMA.S_oeis_a352298_c2
