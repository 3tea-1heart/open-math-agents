import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1

/-!
Split H1 by 1 ∈ A vs 1 ∉ A.
-/

namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H1_R1

open Finset AdditiveCombinatorics

def H1 : Prop :=
  ∀ (A : Finset ℕ), 1 ∈ A → A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 329, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    ∃ n ≤ 650, 7 < sumRep (A : Set ℕ) n

def H2 : Prop :=
  ∀ (A : Finset ℕ), 1 ∉ A → A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 329, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    ∃ n ≤ 650, 7 < sumRep (A : Set ℕ) n

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1.H1 := by
  intro h1 h2 A
  by_cases h : 1 ∈ A
  · exact h1 A h
  · exact h2 A (h)

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H1_R1
