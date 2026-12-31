import OMAReductions.R_Green69_green_69_R1_H2_R2

/-!
Split H2 at k = 303.
-/

namespace OMA.R_Green69_green_69_R1_H2_R2_H2_R1

open Finset Matrix Green69 MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ δ : ℝ, 0 < δ → ∃ B : ℕ,
    ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ)^2 ≤ ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃ z ∈ A, ∃ w ∈ A, z ≠ w ∧
      z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] ∧
      w ≠ p.1 ∧ w ≠ p.2 ∧ w ∈ line[ℝ,p.1,p.2]).card → A.card ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ δ : ℝ, 0 < δ → ∃ B : ℕ,
    ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ)^2 ≤ ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃ z ∈ A, ∃ w ∈ A, z ≠ w ∧
      z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] ∧
      w ≠ p.1 ∧ w ≠ p.2 ∧ w ∈ line[ℝ,p.1,p.2]).card → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1_H2_R2.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Green69_green_69_R1_H2_R2_H2_R1
