-- corrects: oeis-a359494
import Mathlib

/-!
# A359494: zeroless numbers that are products of powers of their own digits

Source: https://oeis.org/A359494
Credit: Sudharsan Rajendiran

The sequence lists the numbers `k` without the decimal digit 0 that are a product of powers whose
bases are digits of `k` and whose exponents are nonnegative integers. The question: is the
sequence finite?

What changed: the original statement also said that there are exactly 11055 terms, which is not
asked. That claim is left out.

A digit may occur several times. One exponent for each distinct digit is the same as one exponent
for each position.
-/

namespace OMA.S_oeis_a359494_c2

/-- k is zeroless and is a product of nonnegative powers of its own decimal digits. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ 0 ∉ Nat.digits 10 k ∧
    ∃ e : ℕ → ℕ, k = ∏ d ∈ (Nat.digits 10 k).toFinset, d ^ e d

/-- The sequence is finite. -/
theorem main :
    {k : ℕ | IsTerm k}.Finite := by
  sorry

end OMA.S_oeis_a359494_c2
