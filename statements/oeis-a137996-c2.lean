-- corrects: oeis-a137996
import Mathlib

/-!
# A137996: numbers that are a triangular number plus zero or a prime = 1 (mod 4)

Source: https://oeis.org/A137996
Credit: @niclorusso

The question: are the 123 numbers listed in A137996, from 2 to 88956, the only positive integers `n`
that cannot be written as `n = p + k(k+1)/2` with `k ≥ 0` and `p = 0` or `p` a prime with
`p ≡ 1 (mod 4)`?

What changed: the original statement was about all primes `p`, with the single exception 216. The
source gives this as a related question. Here the question itself is stated.

`main` says that every `n > 88956` has such a representation. For `n ≤ 88956` the exceptions are
found by a finite computation: there are exactly 123, from 2 to 88956, as listed.

## Not covered

The related question: 216 is the only positive integer that is not a triangular number plus zero or
a prime.
-/

namespace OMA.S_oeis_a137996_c2

/-- `n = p + k(k+1)/2` for some `k` and some `p` that is zero or a prime `≡ 1 (mod 4)`. -/
def IsTriangularPlus (n : ℕ) : Prop :=
  ∃ p k : ℕ, (p = 0 ∨ (p.Prime ∧ p % 4 = 1)) ∧ n = p + k * (k + 1) / 2

/-- Every integer above the last listed exception is such a sum. -/
theorem main : ∀ n : ℕ, 88956 < n → IsTriangularPlus n := by
  sorry

end OMA.S_oeis_a137996_c2
