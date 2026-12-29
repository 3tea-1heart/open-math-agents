-- corrects: oeis-a239232
import Mathlib

/-!
# A239232: a prime p(n+k) + 1 with 0 < k ≤ n, for the partition function p

Source: https://oeis.org/A239232
Credit: @azmiozgen

Let `p(m)` be the number of partitions of `m`. The question: is there, for every integer `n > 3`,
an integer `k` with `0 < k ≤ n` such that `p(n+k) + 1` is prime?

What changed: the original statement joined this with two other claims, on primes `p(n+k) - 1` for
`n > 15` and primes `p(n+k)` for `n > 38`. A counterexample to one of those would have refuted it
without answering the question. Here only the question is stated.

The negation of `main` gives an `n > 3` such that none of `p(n+1) + 1, ..., p(2n) + 1` is prime.

## Not covered

The two other claims of the original file.
-/

namespace OMA.S_oeis_a239232_c2

/-- The number of partitions of `n`. -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- For every `n > 3` some `k` with `0 < k ≤ n` makes `p(n+k) + 1` prime. -/
theorem main : ∀ n : ℕ, 3 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (p (n + k) + 1).Prime := by
  sorry

end OMA.S_oeis_a239232_c2
