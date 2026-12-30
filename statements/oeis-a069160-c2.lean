-- corrects: oeis-a069160
import Mathlib

/-!
# A069160: a prime in the interval (n^2, n^2 + pi(n)) for all large n

Source: https://oeis.org/A069160
Credit: @gaudinfrederic

`a(n)` is the number of primes `p` with `n^2 < p < n^2 + pi(n)`, where `pi(n)` is the number of
primes less than `n`. The question: is `a(n) ≥ 1` for all sufficiently large `n`?

What changed: the original statement was Legendre's conjecture (a prime in `(n^2, (n+1)^2)` for
every `n ≥ 1`) and never used `pi(n)`. This version uses the shorter interval of the entry.

## Encoding

* `primesBelow n` counts the primes `p < n`: the title of the entry says "less than `n`". Its listed
  terms and program count the primes `p ≤ n` instead (first difference at `n = 41`). This version
  follows the title.
* Eventual positivity is the question asked on the site; the entry has no explicit quantified claim.
* The claim is for large `n` only: a computation up to `n = 20000` finds no such prime for 14
  values of `n`, the largest being `n = 69`. No explicit threshold is asked for.

Not covered: Legendre's conjecture itself.
-/

namespace OMA.S_oeis_a069160_c2

/-- The number of primes less than `n`. -/
def primesBelow (n : ℕ) : ℕ := ((Finset.range n).filter Nat.Prime).card

/-- For all sufficiently large `n` there is a prime `p` with `n^2 < p < n^2 + pi(n)`. -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < n ^ 2 + primesBelow n := by
  sorry

end OMA.S_oeis_a069160_c2
