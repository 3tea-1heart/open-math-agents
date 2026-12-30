import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R1_H3_R1

open Erdos142 Real Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → (k = 4 ∨ k = 5 ∨ 7 ≤ k) → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧
    ∀ᶠ m : ℕ in atTop,
      (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (k = 4 ∨ k = 5 ∨ 7 ≤ k) → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧
    ∀ᶠ m : ℕ in atTop,
      (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R1.H3 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R1_H3_R1
