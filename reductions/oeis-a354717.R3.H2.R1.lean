import OMAReductions.R_oeis_a354717_R3

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R3_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ m : ℕ, 1 < m → ∀ B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
      ¬ ∃ i ≥ 4, i%4 ≠ 0 ∧ a i = m^d*p^e ∧
        ∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
          (∀ l, min i j < l → l < max i j → l%4 = 0) →
          (a j).Coprime m ∧ p ∣ a j

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ m : ℕ, 1 < m → ∀ B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
      ¬ ∃ i ≥ 4, i%4 ≠ 0 ∧ a i = m^d*p^e ∧
        ∀ j : ℕ, j%4 ≠ 0 → j ≠ i → j ≤ i+2 → i ≤ j+2 →
          (∀ l, min i j < l → l < max i j → l%4 = 0) →
          (a j).Coprime m ∧ p ∣ a j

theorem main : H1 → H2 → OMA.R_oeis_a354717_R3.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R3_H2_R1
