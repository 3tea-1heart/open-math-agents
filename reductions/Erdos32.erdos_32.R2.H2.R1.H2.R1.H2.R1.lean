import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

/-!
Split H2 on 0 ∈ B.
-/

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1_H2_R1

open Filter Finset
open scoped Classical

def H1 : Prop :=
  ∀ B : Set ℕ, 0 ∈ B → (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) ≤
        C * (Real.log N) ^ (1 / 2 + ε)) →
    ∃ S : ℕ → Finset ℕ,
      (∀ k : ℕ, ∀ a ∈ S k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
      (∀ a : ℕ, (∃ b₁ ∈ B, ∃ b₂ ∈ B, a = b₁ + b₂) → ∃ j : ℕ, a ∈ S j) ∧
      (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        M * (∑ j ∈ Finset.range (k + 1), (S j).card) ≤ k ^ 2)

def H2 : Prop :=
  ∀ B : Set ℕ, 0 ∉ B → (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) ≤
        C * (Real.log N) ^ (1 / 2 + ε)) →
    ∃ S : ℕ → Finset ℕ,
      (∀ k : ℕ, ∀ a ∈ S k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
      (∀ a : ℕ, (∃ b₁ ∈ B, ∃ b₂ ∈ B, a = b₁ + b₂) → ∃ j : ℕ, a ∈ S j) ∧
      (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        M * (∑ j ∈ Finset.range (k + 1), (S j).card) ≤ k ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 B
  by_cases h : 0 ∈ B
  · exact h1 B h
  · exact h2 B h

end OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1_H2_R1
