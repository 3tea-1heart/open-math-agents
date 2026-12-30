import OMAReductions.R_Erdos41_erdos_41_R4

/-!
Split H1 by (1 : ℕ) ∈ A vs (1 : ℕ) ∉ A.
-/

namespace OMA.R_Erdos41_erdos_41_R4_H1_R1

open Filter Set Erdos41

def H1 : Prop :=
  ∀ (A : Set ℕ), (1 : ℕ) ∈ A → NtupleCondition A 3 → A.Infinite →
    ∀ δ > (0 : ℝ), ∃ᶠ N : ℕ in atTop,
      ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ δ

def H2 : Prop :=
  ∀ (A : Set ℕ), (1 : ℕ) ∉ A → NtupleCondition A 3 → A.Infinite →
    ∀ δ > (0 : ℝ), ∃ᶠ N : ℕ in atTop,
      ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R4.H1 := by
  intro h1 h2 A
  by_cases h : (1 : ℕ) ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_Erdos41_erdos_41_R4_H1_R1
