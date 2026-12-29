import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1

/-!
Split H1 on 0 ∈ A.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1_H1_R1

open Set

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
    (∀ B : ℕ, ∃ k : ℕ,
      B * 2^k < (A ∩ Icc 1 (2^k)).ncard^2 * k ∧
      B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k) →
    ∀ d J : ℕ, 0 < d → ∃ j, J ≤ j ∧ d * (A ∩ Icc 1 (2^j)).ncard ^ 2 * j ≤ 2 ^ j

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
    (∀ B : ℕ, ∃ k : ℕ,
      B * 2^k < (A ∩ Icc 1 (2^k)).ncard^2 * k ∧
      B * 2^k < (A ∩ Ioc (2^k) (2^(k+4))).ncard^2 * k) →
    ∀ d J : ℕ, 0 < d → ∃ j, J ≤ j ∧ d * (A ∩ Icc 1 (2^j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H2_R1_H1_R1
