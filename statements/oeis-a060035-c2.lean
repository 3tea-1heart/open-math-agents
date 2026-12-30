-- corrects: oeis-a060035
import Mathlib

/-!
# A060035: no power of 2 has exactly 42 digits 2 in base 3

Source: https://oeis.org/A060035
Credit: @azmiozgen

Let `a(n)` be the least `m ≥ 0` such that `2^m`, written in base 3, has exactly `n` digits equal to
2, or `-1` if there is none. The question: is `a(42) = -1`, that is, does no power of 2 have exactly
42 digits equal to 2 in base 3?

What changed: the original statement was a related conjecture of Erdős, quoted with the question:
`2^m` has a digit 2 in base 3 for every `m > 8`. It does not answer the question, and does not
follow from it.

`(Nat.digits 3 (2 ^ m)).count 2` is the number of digits 2 of `2^m` in base 3.

## Not covered

The conjecture of Erdős.
-/

namespace OMA.S_oeis_a060035_c2

/-- No power of 2 has exactly 42 digits equal to 2 in base 3. -/
theorem main : ∀ m : ℕ, (Nat.digits 3 (2 ^ m)).count 2 ≠ 42 := by
  sorry

end OMA.S_oeis_a060035_c2
