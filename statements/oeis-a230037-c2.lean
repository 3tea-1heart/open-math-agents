-- corrects: oeis-a230037
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A230037, https://oeis.org/A230037
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a230037_c2

def TwinCenter (t : ℕ) : Prop := (t - 1).Prime ∧ (t + 1).Prime

theorem main :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime) ∧
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, (x = 1 ∨ x = 5) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧
      TwinCenter (6 * y) ∧ TwinCenter (6 * z) ∧ TwinCenter (6 * x * y)) := by
  sorry

end OMA.S_oeis_a230037_c2
