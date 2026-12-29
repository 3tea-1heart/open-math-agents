import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → k % 2 = 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (m : ℕ) (B : Finset (ZMod (2 ^ m))), (B : Set (ZMod (2 ^ m))).IsAPOfLengthFree k →
      (B.card : ℝ) * (m : ℝ) ^ 2 ≤ D * (2 : ℝ) ^ m

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → k % 2 = 0 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (m : ℕ) (B : Finset (ZMod (2 ^ m))), (B : Set (ZMod (2 ^ m))).IsAPOfLengthFree k →
      (B.card : ℝ) * (m : ℝ) ^ 2 ≤ D * (2 : ℝ) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
