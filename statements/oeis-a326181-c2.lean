-- corrects: oeis-a326181
import Mathlib

/-!
# A326181: numbers with `σ(σ(n)) = 3 σ(n)`

Source: https://oeis.org/A326181
Credit: @jarrettbranch

The question: is the set of the positive integers `n` with `σ(σ(n)) = 3 * σ(n)` finite, with
exactly 756 elements? Here `σ` is the sum of the divisors.

What changed: the original statement asked only for the finiteness. The number 756 is part of the
question: a further solution would answer it.
-/

namespace OMA.S_oeis_a326181_c2

/-- The positive integers with `σ(σ(n)) = 3 σ(n)`. -/
def terms : Set ℕ := {n : ℕ | 0 < n ∧ ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =
    3 * ArithmeticFunction.sigma 1 n}

/-- The set is finite and has exactly 756 elements. -/
theorem main :
    terms.Finite ∧ terms.ncard = 756 := by
  sorry

end OMA.S_oeis_a326181_c2
