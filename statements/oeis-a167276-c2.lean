-- corrects: oeis-a167276
import Mathlib

/-!
# A167276: primes p with p^2 + 1 = x^2 + y^2 for primes x and y

Source: https://oeis.org/A167276
Credit: @caprest

The question: are there infinitely many primes `p` for which there exist primes `x` and `y` with
`p^2 + 1 = x^2 + y^2`?

What changed: the original statement asked for infinitely many such `p` that end in the digit 3.
This is a stronger claim, and refuting it would not answer the question. The condition on the last
digit is removed.

The negation of `main` says that only finitely many such primes `p` exist. The first ones are
`7, 13, 17, 23`; for instance `7^2 + 1 = 5^2 + 5^2`.

## Not covered

The stronger expectation that infinitely many of these primes end in the digit 3 (A030431).
-/

namespace OMA.S_oeis_a167276_c2

/-- `p` is a prime and `p^2 + 1` is the sum of the squares of two primes. -/
def IsMember (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ p ^ 2 + 1 = x ^ 2 + y ^ 2

/-- Infinitely many primes `p` have `p^2 + 1 = x^2 + y^2` with `x` and `y` prime. -/
theorem main : Set.Infinite {p : ℕ | IsMember p} := by
  sorry

end OMA.S_oeis_a167276_c2
