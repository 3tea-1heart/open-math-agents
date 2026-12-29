import OMAReductions.R_mse_3897185_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_mse_3897185_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → ¬ (2 * n - 1).Prime → (∀ q : ℕ, q.Prime → q ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod q) ∣ n - 1) → n = 4 → ¬ Nat.Prime ((n - 1) ^ n + n)
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → ¬ (2 * n - 1).Prime → (∀ q : ℕ, q.Prime → q ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod q) ∣ n - 1) → n ≠ 4 → ¬ Nat.Prime ((n - 1) ^ n + n)
theorem main : H1 → H2 → OMA.R_mse_3897185_R2.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  intro h4
  by_cases h : n = 4
  · exact hA n h1 h2 h3 h4 h
  · exact hB n h1 h2 h3 h4 h
end OMA.R_mse_3897185_R2_H2_R1
