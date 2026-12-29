import OMAReductions.R_oeis_a354717_R1_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a354717

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∃ C : ℕ, ∀ R : ℕ, ∃ B ≥ R, ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∃ E : Finset ℕ, B * E.card ≤ C * N ∧
      ∀ i < N, i ∉ E → ∀ j < i, i ≤ j + 3 → ¬ (a j).Coprime (a i) →
        ∃ p ≤ B, Nat.Prime p ∧ p ∣ a j ∧ p ∣ a i

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∃ C : ℕ, ∀ R : ℕ, ∃ B ≥ R, ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∃ E : Finset ℕ, B * E.card ≤ C * N ∧
      ∀ i < N, i ∉ E → ∀ j < i, i ≤ j + 3 → ¬ (a j).Coprime (a i) →
        ∃ p ≤ B, Nat.Prime p ∧ p ∣ a j ∧ p ∣ a i

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R1_H2_R1
