-- corrects: mo-464189
import Mathlib

/-!
# Number of zeros of the zeta function along horizontal lines

Source: https://mathoverflow.net/questions/464189
Credit: @romechenko

The question: can two distinct nontrivial zeros have the same imaginary part? `main` states that
they cannot, for the zeros in the upper half-plane. Reflection in the critical line explains why
this is equivalent to the Riemann hypothesis.

What changed: the original statement also asserted that every zero is simple. The page asks about
two distinct zeros, and a double zero on the critical line would have refuted the original without
answering the question. That part is left out.
-/

namespace OMA.S_mo_464189_c2

/-- Nontrivial zeros at the given height in the upper half of the critical strip. -/
def ZerosAt (t : ℝ) :=
  { s : ℂ // 0 < s.re ∧ s.re < 1 ∧ s.im = t ∧ riemannZeta s = 0 }

/-- Two nontrivial zeros with the same positive imaginary part are equal. -/
theorem main :
    ∀ t : ℝ, 0 < t →
      ∀ z w : ZerosAt t, z = w := by
  sorry

end OMA.S_mo_464189_c2
