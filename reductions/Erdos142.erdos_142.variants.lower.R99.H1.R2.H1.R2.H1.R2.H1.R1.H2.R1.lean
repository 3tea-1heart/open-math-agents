import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ C c e : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < e ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ C * (N : ℝ) * exp (-(c * (log N) ^ e))

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ C c e : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < e ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ C * (N : ℝ) * exp (-(c * (log N) ^ e))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2_H1_R1_H2_R1
