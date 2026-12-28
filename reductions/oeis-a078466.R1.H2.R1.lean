import OMAReductions.R_oeis_a078466_R1

/-!
Split H2 at y 0 = 300.
-/

namespace OMA.R_oeis_a078466_R1_H2_R1

open OMA.S_oeis_a078466

def H1 : Prop :=
  ∀ y : ℕ → ℕ, y 0 ≤ 300 → (∀ i, y (i + 2) = step (y i) (y (i + 1))) →
    Nat.Coprime (y 0) (y 1) →
    (∃ p : ℕ, 0 < p ∧ y p = y 0 ∧ y (p + 1) = y 1) →
    ∃ l : ℕ, y l = 1 ∧ (y (l + 1) = 1 ∨ y (l + 1) = 2)

def H2 : Prop :=
  ∀ y : ℕ → ℕ, 300 < y 0 → (∀ i, y (i + 2) = step (y i) (y (i + 1))) →
    Nat.Coprime (y 0) (y 1) →
    (∃ p : ℕ, 0 < p ∧ y p = y 0 ∧ y (p + 1) = y 1) →
    ∃ l : ℕ, y l = 1 ∧ (y (l + 1) = 1 ∨ y (l + 1) = 2)

theorem main : H1 → H2 → OMA.R_oeis_a078466_R1.H2 := by
  intro h1 h2 y
  by_cases h : y 0 ≤ 300
  · exact h1 y h
  · exact h2 y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a078466_R1_H2_R1
