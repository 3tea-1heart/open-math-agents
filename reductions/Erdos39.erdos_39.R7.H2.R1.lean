import OMAReductions.R_Erdos39_erdos_39_R7

/-!
Split H2 on 0 ∈ S.
-/

namespace OMA.R_Erdos39_erdos_39_R7_H2_R1

open Filter

def H1 : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ S).ncard : ℝ)) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
        fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

def H2 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
      fun N : ℕ => (((Set.Icc 1 N) ∩ S).ncard : ℝ)) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∀ m : ℕ, (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3))) =O[atTop]
        fun N : ℕ => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R7.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S h

end OMA.R_Erdos39_erdos_39_R7_H2_R1
