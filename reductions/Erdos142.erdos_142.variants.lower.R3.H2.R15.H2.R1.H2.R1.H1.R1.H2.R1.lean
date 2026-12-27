import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1

/-!
Split H2 at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1

open Erdos142 Filter Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in Filter.atTop,
    (Erdos142.r k (2 ^ (2 ^ j)) : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ C * ((2 ^ (2 ^ j) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 304
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1_H2_R1
