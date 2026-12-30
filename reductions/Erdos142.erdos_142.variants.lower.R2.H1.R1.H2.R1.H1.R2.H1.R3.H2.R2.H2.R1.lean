import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2

/-!
Split H2 at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2_H2_R1

open Erdos142 Filter Real
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (N : ℕ) (S : Finset ℕ),
    N₀ ≤ N → S ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (N : ℕ) (S : Finset ℕ),
    N₀ ≤ N → S ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 304
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2_H2_R1
