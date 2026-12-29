import OMAReductions.R_wpc_omv_conjecture_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_wpc_omv_conjecture_R2_H2_R1

open OMA.S_wpc_omv_conjecture

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 1 →
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧
      SolvesOMvInTime alg T

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 1 →
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧
      SolvesOMvInTime alg T

theorem main : H1 → H2 → OMA.R_wpc_omv_conjecture_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_wpc_omv_conjecture_R2_H2_R1
