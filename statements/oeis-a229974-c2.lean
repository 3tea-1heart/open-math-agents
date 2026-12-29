-- corrects: oeis-a229974
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A229974, https://oeis.org/A229974
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a229974_c2

def TwinCenter (t : ℕ) : Prop := (t - 1).Prime ∧ (t + 1).Prime

theorem main :
    (∀ n : ℕ, 3 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime) ∧
    (∀ n : ℕ, 3 < n → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ TwinCenter (2 * x * y) ∧ TwinCenter (2 * x * y * z)) := by
  sorry

end OMA.S_oeis_a229974_c2
