-- corrects: oeis-a377224
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A377224, https://oeis.org/A377224
   The first edition by @niclorusso covered only the existence clause. -/

namespace OMA.S_oeis_a377224_c2

def form (x : ℤ) : ℤ := x * (5 * x + 1)

def Represents (n : ℕ) : ℤ × ℤ × ℤ → Prop
  | (x, y, z) =>
      form y ≤ form z ∧ 2 * (n : ℤ) = 2 * form x + form y + form z

theorem main :
    ∀ n : ℕ, ((∃ t, Represents n t) ↔ n ≠ 1) ∧
      ((∃! t, Represents n t) →
        n ∈ ({0, 2, 3, 5, 7, 14, 16, 19, 37, 43, 58, 61, 79} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a377224_c2
