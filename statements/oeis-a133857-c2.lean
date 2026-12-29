-- corrects: oeis-a133857
import Mathlib

/-!
# A133857: infinitely many k with (18^k - 1)/17 prime

Source: https://oeis.org/A133857
Credit: Paul Bourdelais

The question: are there infinitely many `k` such that `(18^k - 1)/17` is prime?

What changed: the original statement was an asymptotic formula, with a precise constant, for the
number of these primes up to `x`. It is stronger than the question, and a failure of the constant
would not answer it.

For `k = 0` and `k = 1` the value is 0 and 1, which are not prime. The division by 17 is exact.

## Not covered

The asymptotic count of the Generalized Repunit Conjecture.
-/

namespace OMA.S_oeis_a133857_c2

/-- The value of the base-eighteen repunit of length `k`. -/
def repunit (k : ℕ) : ℕ := (18 ^ k - 1) / 17

/-- Infinitely many base-eighteen repunits are prime. -/
theorem main : {k : ℕ | (repunit k).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a133857_c2
