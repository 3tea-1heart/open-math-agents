-- corrects: oeis-a282173
import Mathlib

/-!
# A282173: Expansion of (Sum_{k>=0} x^(k*(k+1)*(2*k+1)/6))^6.

Source: https://oeis.org/A282173
Credit: @luciusacarr

a(n) is the number of ways to write n as an ordered sum of 6 square pyramidal numbers (A000330:
0, 1, 5, 14, 30, ...). The question: is a(n) > 0 for all n, that is, is every nonnegative integer a
sum of six square pyramidal numbers?

What changed: the original statement also contained the generalized conjecture for the k-gonal
pyramidal numbers, which the page only mentions in a note. It is left out, together with the
equivalent form "at most 6" of the question.

The square pyramidal numbers are `m(m+1)(2m+1)/6` for `m ≥ 0` (0 included, as in the generating
function).
-/

namespace OMA.S_oeis_a282173_c2

/-- `m` is a square pyramidal number (A000330), 0 included. -/
def IsSquarePyramidal (m : ℕ) : Prop := ∃ t : ℕ, m = t * (t + 1) * (2 * t + 1) / 6

/-- Every n is a sum of 6 square pyramidal numbers. -/
theorem main :
    ∀ n : ℕ, ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  sorry

end OMA.S_oeis_a282173_c2
