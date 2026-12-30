-- corrects: oeis-a242247
import Mathlib

/-!
# A242247: a bound for the k whose Goldbach representations all use one of the first n primes

Source: https://oeis.org/A242247

Let `a(n)` be the largest `k ≤ n^2 + 1` such that every representation `2k = p + q` with `p` and
`q` prime uses at least one of the first `n` primes, or 0 if there is no such `k`. The question: is
`a(n) < n * log(2n)^2` for every `n ≥ 3`?

What changed: the original statement joined this with a stronger form of Goldbach's conjecture,
which the page mentions only in its notes. A proof of the bound would not have proved it. Here
only the bound is stated.

## Conventions

* With `p ≤ q`, a representation uses one of the first `n` primes exactly when `p` is at most the
  `n`-th prime `Nat.nth Nat.Prime (n - 1)`.
* The set of admissible `k` is bounded by `n^2 + 1`, so `sSup` is its largest element, and it is 0
  if the set is empty. `log` is the natural logarithm.
* The negation of `main` gives an `n ≥ 3` with `a(n) ≥ n * log(2n)^2`.

## Not covered

The claim that the number of Goldbach representations of `2k` tends to infinity with `k`.
-/

namespace OMA.S_oeis_a242247_c2

/-- The largest `k ≤ n^2 + 1` such that every Goldbach representation of `2k` uses one of the first
`n` primes, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ^ 2 + 1 ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * k → p ≤ Nat.nth Nat.Prime (n - 1)}

/-- `a(n) < n * log(2n)^2` for every `n ≥ 3`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → (a n : ℝ) < (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := by
  sorry

end OMA.S_oeis_a242247_c2
