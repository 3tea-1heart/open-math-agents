-- corrects: oeis-a072540
import Mathlib

/-!
# A072540: five differences that never occur between consecutive Ulam numbers

Source: https://oeis.org/A072540

The Ulam numbers start with 1 and 2. Each next one is the smallest larger integer that is a sum of
two distinct earlier Ulam numbers in exactly one way. The question: is it true that none of 23, 26,
28, 31, 33 is the difference of two consecutive Ulam numbers?

What changed: the original statement also contained the six gaps 6, 11, 14, 16, 18 and 21, which the
question does not ask about.

The Ulam sequence exists and is unique, so `∃ a, IsUlamSequence a ∧ ...` is a statement about it.
The sequence is increasing, so the subtraction in `ℕ` is the usual one.
-/

namespace OMA.S_oeis_a072540_c2

/-- The five gaps of the question. -/
def conjecturedGaps : Finset ℕ :=
  {23, 26, 28, 31, 33}

/-- The number of pairs `i < j < n` with `a i + a j = x`. -/
def representations (a : ℕ → ℕ) (n x : ℕ) : ℕ :=
  (((Finset.range n).product (Finset.range n)).filter fun ij =>
    ij.1 < ij.2 ∧ a ij.1 + a ij.2 = x).card

/-- The Ulam numbers, indexed from 0: `1, 2, 3, 4, 6, 8, 11, 13, ...`. -/
def IsUlamSequence (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n →
    IsLeast {x | a (n - 1) < x ∧ representations a n x = 1} (a n)

/-- None of 23, 26, 28, 31, 33 is a difference of two consecutive Ulam numbers. -/
theorem main :
    ∃ a : ℕ → ℕ, IsUlamSequence a ∧ ∀ n : ℕ, a (n + 1) - a n ∉ conjecturedGaps := by
  sorry

end OMA.S_oeis_a072540_c2
