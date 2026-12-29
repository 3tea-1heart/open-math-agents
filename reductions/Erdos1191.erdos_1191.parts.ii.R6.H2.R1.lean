import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R6

/-!
Split H2 on 0 ∈ S.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R6_H2_R1

open Filter Real
open scoped Topology

def H1 : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          ((S ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
        ∀ k : ℕ, K₀ ≤ k →
          δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
            ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c

def H2 : Prop :=
  ∀ S : Set ℕ, 0 ∉ S → (∀ s : ℕ, {p : ℕ × ℕ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = s}.ncard ≤ 2) →
    (∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
      ∀ k : ℕ, K₀ ≤ k →
        δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          ((S ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c) →
    ∃ A : Set ℕ, A ⊆ S ∧ IsSidon A ∧
      ∃ (c δ : ℝ) (K₀ : ℕ), 0 < c ∧ 0 < δ ∧ 1 ≤ K₀ ∧
        ∀ k : ℕ, K₀ ≤ k →
          δ * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
            ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) * (log (2 ^ k : ℕ)) ^ c

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R6.H2 := by
  intro h1 h2 S
  by_cases h : 0 ∈ S
  · exact h1 S h
  · exact h2 S h

end OMA.R_Erdos1191_erdos_1191_parts_ii_R6_H2_R1
