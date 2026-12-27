import OMAReductions.R_oeis_a354717_R1_H2_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2_H1_R1

open OMA.S_oeis_a354717

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ b : ℕ, 0 < b → ∀ B : ℕ,
    ∃ q > B, Nat.Prime q ∧ ∃ n ≥ 4, n%4 ≠ 0 ∧
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j) ∧
      (∀ t ≥ 4, t < n → t%4 ≠ 0 →
        ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j)) ∧
      (∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime b)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ b : ℕ, 0 < b → ∀ B : ℕ,
    ∃ q > B, Nat.Prime q ∧ ∃ n ≥ 4, n%4 ≠ 0 ∧
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → q ∣ a j) ∧
      (∀ t ≥ 4, t < n → t%4 ≠ 0 →
        ¬ (∀ j < t, t ≤ j+3 → j%4 ≠ 0 → q ∣ a j)) ∧
      (∀ j < n, n ≤ j+3 → j%4 = 0 → (a j).Coprime b)

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R2_H1_R1
