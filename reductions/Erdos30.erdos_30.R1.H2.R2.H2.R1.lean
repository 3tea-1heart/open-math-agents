import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - (a : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + ε) ≤ (b : ℝ) - (a : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R1
