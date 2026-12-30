import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |(∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)) / (H : ℝ)|) /
        (N : ℝ) ≤ ε

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |(∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)) / (H : ℝ)|) /
        (N : ℝ) ≤ ε

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1_H2_R1
