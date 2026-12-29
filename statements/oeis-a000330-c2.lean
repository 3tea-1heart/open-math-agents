-- corrects: oeis-a000330
import Mathlib

/-!
# A000330: sums of three generalized square pyramidal numbers

Source: https://oeis.org/A000330
Credit: @Heart-galaxy

The question: is every integer a sum of three generalized square pyramidal numbers
`m (m + 1) (2 m + 1) / 6`, where `m` is any integer, negative ones included?

What changed: the original statement was the stronger conjecture for the generalized `r`-gonal
pyramidal numbers, for every `r ≥ 3`. The page asks for the square ones, the case `r = 4`. A
counterexample for another `r` would not answer it.

The division by 6 is exact.
-/

namespace OMA.S_oeis_a000330_c2

/-- The generalized square pyramidal number of index `m`. -/
def squarePyramidal (m : ℤ) : ℤ := m * (m + 1) * (2 * m + 1) / 6

theorem main : ∀ z : ℤ, ∃ a b c : ℤ,
    z = squarePyramidal a + squarePyramidal b + squarePyramidal c := by
  sorry

end OMA.S_oeis_a000330_c2
