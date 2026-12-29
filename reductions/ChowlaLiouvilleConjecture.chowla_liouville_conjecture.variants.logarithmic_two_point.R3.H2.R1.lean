import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3

/-!
Split H2 at a = 301.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1

open Filter Topology Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ 301 → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

def H2 : Prop :=
  ∀ a : ℕ, 301 < a → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3.H2 := by
  intro h1 h2 a hn
  by_cases h : a ≤ 301
  · exact h1 a hn h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1
