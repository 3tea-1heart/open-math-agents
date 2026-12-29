-- corrects: oeis-a091182
import Mathlib

/-!
# A091182: every n > 3120 is x + y with xy - 1 and xy + 1 both prime

Source: https://oeis.org/A091182
Credit: @Halldon

The question (conjecture of Zhi-Wei Sun, 2012): can every integer `n > 3120` be written as
`n = x + y` with integers `x ≥ y > 0` such that `xy - 1` and `xy + 1` are both prime?

What changed: the original statement joined this with Sun's general conjecture on `xy - m` and
`xy + m`, which is a separate and stronger claim.

Since `xy ≥ 1`, the subtraction `xy - 1` in `ℕ` is the usual one.

## Not covered

The general conjecture with an offset `m`.
-/

namespace OMA.S_oeis_a091182_c2

/-- Both integers at distance m from xy are positive primes. -/
def primePair (m x y : ℕ) : Prop :=
  Nat.Prime (x * y - m) ∧ Nat.Prime (x * y + m)

/-- Every `n > 3120` is `x + y` with `x ≥ y > 0` and `xy - 1`, `xy + 1` both prime. -/
theorem main : ∀ n : ℕ, 3120 < n →
    ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y := by
  sorry

end OMA.S_oeis_a091182_c2
