import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Erdos142 Filter Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
