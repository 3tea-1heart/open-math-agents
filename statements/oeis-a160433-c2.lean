-- corrects: oeis-a160433
import Mathlib

/-!
# A160433: the first prime q after n! + 1, and whether q - n! is prime

Source: https://oeis.org/A160433
Credit: Sudharsan Rajendiran

The question: for every `n ≥ 1`, if `q` is the smallest prime greater than `n! + 1`, is `q - n!`
a prime?

What changed: the original statement joined this with three stronger claims, on the second prime
after `n! + 1`, on the growth of A160433 and on the estimate `log(n+1) * sqrt(n+1) / 2`. A
counterexample to one of those would have refuted it without answering the question. Here only
the question is stated.

## Conventions

* `q` is the least element of the set of primes greater than `n! + 1`. This set is never empty, so
  there is exactly one such `q` for each `n`.
* In terms of A160433, `main` says that `a(n) ≥ 2` for every `n ≥ 1`.
* The negation of `main` gives an `n ≥ 1` for which `q - n!` is not prime.

## Not covered

The other claims of the original file: `a(n) ≥ 3` for `n ≥ 2`, `a(n)` tends to infinity, and
`a(n) > log(n+1) * sqrt(n+1) / 2`.
-/

namespace OMA.S_oeis_a160433_c2

/-- If `q` is the smallest prime greater than `n! + 1`, then `q - n!` is prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ,
    IsLeast {p : ℕ | p.Prime ∧ Nat.factorial n + 1 < p} q →
      (q - Nat.factorial n).Prime := by
  sorry

end OMA.S_oeis_a160433_c2
