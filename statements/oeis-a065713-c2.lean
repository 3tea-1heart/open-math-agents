-- corrects: oeis-a065713
import Mathlib

/-!
# A065713: the sum of the digits of 4^n

Source: https://oeis.org/A065713
Credit: @max-otc

Let `a(n)` be the sum of the decimal digits of `4^n`. The question: is `a(n)` asymptotic to
`9 * log_10(2) * n` as `n` tends to infinity?

What changed: the original statement joined this with the lower bound `a(n) > log_4(n) + 1/2` for
`n > 0`, which is given with the question as known. Here only the question is stated.

`main` says that the quotient of `a(n)` and `9 * log_10(2) * n` tends to 1.

## Not covered

The known lower bound.
-/

namespace OMA.S_oeis_a065713_c2

/-- Sum of the decimal digits of 4^n (offset 0). -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (4 ^ n)).sum

/-- `a(n) ~ 9 * log_10(2) * n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a065713_c2
