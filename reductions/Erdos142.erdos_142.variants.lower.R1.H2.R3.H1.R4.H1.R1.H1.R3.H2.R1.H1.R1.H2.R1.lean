import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

/-!
Split H2 by 1 ∈ T vs 1 ∉ T.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (T : Finset ℕ), 1 ∈ T → T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    (∀ a d : ℕ, 0 < d → a + 31 * d ≤ 90 →
      ((Finset.Icc 1 32).filter (fun j => a + (j - 1) * d ∈ T)).card ≤ 18) → T.card ≤ 40

def H2 : Prop :=
  ∀ (T : Finset ℕ), 1 ∉ T → T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 →
    (∀ a d : ℕ, 0 < d → a + 31 * d ≤ 90 →
      ((Finset.Icc 1 32).filter (fun j => a + (j - 1) * d ∈ T)).card ≤ 18) → T.card ≤ 40

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 T
  by_cases h : 1 ∈ T
  · exact h1 T h
  · exact h2 T (h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1
