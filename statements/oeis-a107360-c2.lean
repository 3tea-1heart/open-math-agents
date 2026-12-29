-- corrects: oeis-a107360
import Mathlib

/-!
# A107360: are 3, 5, 7, 13, 17, 19, 31, 61, 127 all the p with 2^p - 1 and (2^p + 1)/3 prime?

Source: https://oeis.org/A107360
Credit: @JeremyDevs

The question: is there another prime `p`, beyond the known terms 3, 5, 7, 13, 17, 19, 31, 61, 127,
such that `2^p - 1` and `(2^p + 1)/3` are both prime? `main` states that there is none.

What changed: the original statement was the New Mersenne Conjecture, which the question mentions
only as related. It does not say whether there are further terms.

## Conventions

* If `2^p - 1` is prime, then `p` is prime, so this is not repeated as a hypothesis.
* The division by 3 is exact for odd `p`. For `p = 2` the quotient in `ℕ` is 1, which is not prime.

## Not covered

The New Mersenne Conjecture.
-/

namespace OMA.S_oeis_a107360_c2

/-- If `2^p - 1` and `(2^p + 1)/3` are both prime, then `p` is one of the nine known terms. -/
theorem main : ∀ p : ℕ, (2 ^ p - 1).Prime → ((2 ^ p + 1) / 3).Prime →
    p ∈ ({3, 5, 7, 13, 17, 19, 31, 61, 127} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a107360_c2
