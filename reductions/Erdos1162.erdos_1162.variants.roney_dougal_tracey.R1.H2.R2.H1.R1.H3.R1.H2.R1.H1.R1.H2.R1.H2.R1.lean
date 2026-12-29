import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at C = 600.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ C : ℕ, 300 < C → C ≤ 600 → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
    IsPGroup 2 D →
    (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + τ * (n : ℝ) * Real.logb 2 (n : ℝ))

def H2 : Prop :=
  ∀ C : ℕ, 600 < C → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
    IsPGroup 2 D →
    (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + τ * (n : ℝ) * Real.logb 2 (n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases h : C ≤ 600
  · exact h1 C hlo h
  · exact h2 C (Nat.lt_of_not_ge h)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
