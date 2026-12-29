import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3

/-!
Split H2 by 1 ∈ D vs 1 ∉ D.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ (D : Finset ℕ), 1 ∈ D → D.card = 3 → (∀ p ∈ D, 5 ≤ p ∧ p.Prime) →
    ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ n →
    (∀ p ∈ D, n.factorization p=1) → padicValNat 2 n ≤ b

def H2 : Prop :=
  ∀ (D : Finset ℕ), 1 ∉ D → D.card = 3 → (∀ p ∈ D, 5 ≤ p ∧ p.Prime) →
    ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ n →
    (∀ p ∈ D, n.factorization p=1) → padicValNat 2 n ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3.H2 := by
  intro h1 h2 D
  by_cases h : 1 ∈ D
  · exact h1 D h
  · exact h2 D (h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3_H2_R1
