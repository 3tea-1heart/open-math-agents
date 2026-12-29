-- corrects: oeis-a226476
import Mathlib

/-!
# A226476: numbers whose largest divisors have reciprocals with an integer sum

Source: https://oeis.org/A226476
Credit: @eltociear

A226476 lists the positive integers `n` with a divisor `q` such that the sum of `1/d` over the
divisors `d ≥ q` of `n` is an integer. The question: are there infinitely many such `n`?

What changed: the original statement was that there are infinitely many multiply-perfect numbers
(A007691). This would imply that A226476 is infinite, but the converse is not clear, so refuting
it would not answer the question. Here the question on A226476 itself is stated.

## Conventions

* The page writes `q` for the index of the smallest divisor in the sum. Here `q` is that divisor
  itself, which describes the same sums.
* The sum is taken in the rational numbers.
* For `n = 24` one can take `q = 3`: `1/24 + 1/12 + 1/8 + 1/6 + 1/4 + 1/3 = 1`.
* The negation of `main` says that there are only finitely many such `n`.

## Not covered

The conjecture that there are infinitely many multiply-perfect numbers.
-/

namespace OMA.S_oeis_a226476_c2

/-- `n` is a term of A226476: for some divisor `q` of `n`, the reciprocals of the divisors
`d ≥ q` of `n` have an integer sum. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ∃ q ∈ Nat.divisors n, ∃ z : ℕ,
    ∑ d ∈ (Nat.divisors n).filter (fun d : ℕ => q ≤ d), (1 / (d : ℚ)) = (z : ℚ)

/-- A226476 has infinitely many terms. -/
theorem main : Set.Infinite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a226476_c2
