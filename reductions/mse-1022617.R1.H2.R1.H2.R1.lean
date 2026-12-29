import OMAReductions.R_mse_1022617_R1_H2_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_mse_1022617_R1_H2_R1_H2_R1

open OMA.S_mse_1022617

def H1 : Prop :=
  ∀ r j : ℕ, 300 < r → r ≤ 600 → ∀ a : ℕ → ℕ → ℕ, ∀ L : ℕ → ℕ,
    0 < r → 0 < j → j < L r →
    (∀ i < L 0, a 0 i=Nat.nth Nat.Prime i) →
    (∀ t < r, ∀ i < L (t+1), ∃ b < L t, i < b ∧ a t i ≤ a t b ∧
      (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i) →
    (∀ i, 0 < i → i < j → a r i=0) → a r j ≤ 2

def H2 : Prop :=
  ∀ r j : ℕ, 600 < r → ∀ a : ℕ → ℕ → ℕ, ∀ L : ℕ → ℕ,
    0 < r → 0 < j → j < L r →
    (∀ i < L 0, a 0 i=Nat.nth Nat.Prime i) →
    (∀ t < r, ∀ i < L (t+1), ∃ b < L t, i < b ∧ a t i ≤ a t b ∧
      (∀ u, i < u → u < b → a t u < a t i) ∧ a (t+1) i=a t b-a t i) →
    (∀ i, 0 < i → i < j → a r i=0) → a r j ≤ 2

theorem main : H1 → H2 → OMA.R_mse_1022617_R1_H2_R1.H2 := by
  intro h1 h2 r j hlo
  by_cases h : r ≤ 600
  · exact h1 r j hlo h
  · exact h2 r j (Nat.lt_of_not_ge h)

end OMA.R_mse_1022617_R1_H2_R1_H2_R1
