import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2

/-!
Split H2 by 1 ∈ S vs 1 ∉ S.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset ℕ), 1 ∈ S → (25/16 : ℚ) < ∏ p ∈ S, ((1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2)) → ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
      (∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ (S : Finset ℕ), 1 ∉ S → (25/16 : ℚ) < ∏ p ∈ S, ((1 + 1 / (p : ℚ)) / (1 + 1 / (p : ℚ)^2)) → ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ≤ n.primeFactors.card →
      (∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 S
  by_cases h : 1 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1
