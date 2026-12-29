-- corrects: oeis-a236568
import Mathlib

/-!
# A236568: infinitely many primes p with prime(p+2) + 2 prime

Source: https://oeis.org/A236568
Credit: @prbuckley

A236568 lists the primes `p` such that `prime(p+2) + 2` is also prime, where `prime(k)` is the
`k`-th prime and `prime(1) = 2`. The question: are there infinitely many such `p`?

What changed: the original statement was the pair of conjectures of A236566, on writing `2n` as
`p + q` and `2n + 1` as `2p + q` with such a `p`. These are different and stronger claims, and
refuting them would not answer the question. Here the question on A236568 itself is stated.

## Conventions

* The source does not state this question in words. The infinitude is the question asked on the
  problem page.
* `prime n = Nat.nth Nat.Prime (n - 1)`, so `prime 1 = 2`.
* The negation of `main` says that there are only finitely many such `p`.

## Not covered

The two conjectures of A236566.
-/

namespace OMA.S_oeis_a236568_c2

/-- The `n`-th prime, counting from `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- There are infinitely many primes `p` such that `prime (p + 2) + 2` is prime. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ (prime (p + 2) + 2).Prime} := by
  sorry

end OMA.S_oeis_a236568_c2
