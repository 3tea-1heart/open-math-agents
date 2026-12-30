-- corrects: oeis-a373116
import Mathlib

/-!
# Fibonacci numbers whose digit product is a perfect power (OEIS A373116)

Source: https://oeis.org/A373116
Credit: @jarrettbranch

A373116 lists the Fibonacci numbers whose product of decimal digits is a positive perfect power
(A001597). The question: is this list finite, with `F_85 = 259695496911122585` as its largest term?

What changed: the original statement was only that the list is finite. The largest term is now
stated. It implies the finiteness.

Conventions:
* Perfect powers are `a^b` with `b ≥ 2` (A001597, which includes `1`).
* The digit product of `F` is positive exactly when `F` has no digit 0. `F_0 = 0` is excluded by
  `0 < F`, because its list of digits is empty in Lean and has product 1.
* Control (computed): for `k < 400` the last index is `k = 85`, with digit product `194400^2`.
-/

namespace OMA.S_oeis_a373116_c2

/-- `m` is a perfect power. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ b ∧ m = a ^ b

/-- The set of the terms of A373116. -/
def terms : Set ℕ :=
  {F : ℕ | 0 < F ∧ (∃ k, F = Nat.fib k) ∧ 0 < (Nat.digits 10 F).prod ∧
    IsPerfectPower (Nat.digits 10 F).prod}

/-- The largest term of A373116 is `F_85 = 259695496911122585`. -/
theorem main : IsGreatest terms 259695496911122585 := by
  sorry

end OMA.S_oeis_a373116_c2
