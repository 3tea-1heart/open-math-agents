-- corrects: oeis-a230140
import Mathlib.NumberTheory.PrimeCounting

/- OEIS A230140, https://oeis.org/A230140
   Retains the first edition by @keiichisince1986-bot and adds the omitted claims. -/

namespace OMA.S_oeis_a230140_c2

def InA230138 (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime ∧ (2 * p - 5).Prime

theorem main :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)) ∧
    (∀ n : ℕ, 12 < n → ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x + y + z = n ∧
      InA230138 (6 * x - 1) ∧ InA230138 (6 * y - 1) ∧ InA230138 (6 * z - 1)) := by
  sorry

end OMA.S_oeis_a230140_c2
