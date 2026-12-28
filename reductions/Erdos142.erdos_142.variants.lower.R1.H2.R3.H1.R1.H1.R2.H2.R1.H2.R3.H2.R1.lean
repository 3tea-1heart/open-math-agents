import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3

/-!
Split H2 at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r k (3 ^ m) : ℝ) ≤ C * ((3 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r k (3 ^ m) : ℝ) ≤ C * ((3 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 305
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R3_H2_R1
