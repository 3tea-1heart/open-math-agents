import OMAReductions.R_oeis_a354717_R1_H2_R2_H2_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ i j : ℕ, i < j → j ≤ i+3 → i%4 ≠ 0 → j%4 ≠ 0 →
      p ∣ a i → a j ≤ D*p →
      (p ∣ a j ∨ ∀ k < j, j ≤ k+3 → k%4 ≠ 0 → p ∣ a k) →
      a i < a j + p

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ i j : ℕ, i < j → j ≤ i+3 → i%4 ≠ 0 → j%4 ≠ 0 →
      p ∣ a i → a j ≤ D*p →
      (p ∣ a j ∨ ∀ k < j, j ≤ k+3 → k%4 ≠ 0 → p ∣ a k) →
      a i < a j + p

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H1_R1
