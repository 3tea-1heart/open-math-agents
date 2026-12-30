import OMAReductions.R_oeis_a354717_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R2_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ D B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧
      ∀ n ≥ 4, n%4 ≠ 0 →
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → p ∣ a j) → D*p < a n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ D B C : ℕ, ∃ P : Finset ℕ,
    (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, Nat.Prime p ∧ B < p ∧
      ∀ n ≥ 4, n%4 ≠ 0 →
      (∀ j < n, n ≤ j+3 → j%4 ≠ 0 → p ∣ a j) → D*p < a n

theorem main : H1 → H2 → OMA.R_oeis_a354717_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R2_H2_R1
