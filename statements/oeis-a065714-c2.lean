-- corrects: oeis-a065714
import Mathlib

/-!
# A065714: the number of digits 3 of 2^n

Source: https://oeis.org/A065714
Credit: @luciusacarr

Let `a(n)` be the number of digits equal to 3 in the decimal expansion of `2^n`. The question: is
every value `x ≥ 0` taken by `a(n)` for only finitely many `n ≥ 0`?

What changed: the original statement joined this with numerical data for small `x`: the number
`N(x)` of `n` with `a(n) = x`, and the largest such `n`, called `i(x)`. One wrong entry in the data
would have refuted the statement without answering the question.

`main` is equivalent to `a(n) → ∞`. Its negation gives an `x` that is taken infinitely often.

## Not covered

The observed values `N(0), ..., N(11)` and `i(0), ..., i(18)`.
-/

namespace OMA.S_oeis_a065714_c2

/-- A065714: the number of 3's in the decimal expansion of `2^n`. -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (2 ^ n)).count 3

/-- Every value `x` is taken by `a` only finitely often. -/
theorem main : ∀ x : ℕ, {n : ℕ | a n = x}.Finite := by
  sorry

end OMA.S_oeis_a065714_c2
