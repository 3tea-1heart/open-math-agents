-- corrects: oeis-a237283
import Mathlib

/-!
# A237283: infinitely many primes p with prime(prime(p)) + 2 prime

Source: https://oeis.org/A237283

A237283 lists the primes `p` such that `prime(prime(p)) + 2` is also prime, where `prime(j)` is the
`j`-th prime and `prime(1) = 2`. The question: are there infinitely many such `p`?

What changed: the original statement was part (ii) of the conjecture of A237253, on writing every
integer `n > 22` as `k + m` with two prime conditions. That is a different claim. Here the
question on A237283 itself is stated.

## Conventions

* The source states no conjecture for this sequence. The infinitude is the question asked on the
  problem page.
* `prime j = Nat.nth Nat.Prime (j - 1)`, so `prime 1 = 2`.
* The negation of `main` says that there are only finitely many such `p`.

## Not covered

The conjecture of A237253, in both parts.
-/

namespace OMA.S_oeis_a237283_c2

/-- The `j`-th prime, counting from `prime 1 = 2`. -/
noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- There are infinitely many primes `p` such that `prime (prime p) + 2` is prime. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ (prime (prime p) + 2).Prime} := by
  sorry

end OMA.S_oeis_a237283_c2
