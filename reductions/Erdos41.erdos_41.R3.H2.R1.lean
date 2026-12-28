import OMAReductions.R_Erdos41_erdos_41_R3

/-!
Split H2 on 0 ∈ A.
-/

namespace OMA.R_Erdos41_erdos_41_R3_H2_R1

open Filter Set

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R3.H2 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Erdos41_erdos_41_R3_H2_R1
