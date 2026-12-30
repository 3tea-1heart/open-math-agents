-- corrects: oeis-a270928
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A270928, conjecture (i), https://oeis.org/A270928
   The first edition by @niclorusso omitted the restriction on unique triples. -/

namespace OMA.S_oeis_a270928_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ → Prop
  | (x, y, z) =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ (x.Prime ∨ y.Prime ∨ z.Prime) ∧
        x * (x - 1) / 2 + y * (y - 1) / 2 + z * (z - 1) / 2 = n

theorem main :
    ∀ n : ℕ, 1 ≤ n → ((∃ t, Represents n t) ↔ n ≠ 225) ∧
      ((∃! t, Represents n t) →
        n ∈ ({1, 2, 4, 5, 6, 8, 11, 14, 15, 18, 20, 29, 36, 50, 53, 60, 62,
          96, 117, 119, 218, 411, 540, 645, 1125, 1590, 2346, 4068} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a270928_c2
