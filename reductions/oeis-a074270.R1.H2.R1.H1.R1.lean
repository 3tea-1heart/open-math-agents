import OMAReductions.R_oeis_a074270_R1_H2_R1

/-!
Split H1 at P.natDegree = 10.
-/

namespace OMA.R_oeis_a074270_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ P : Polynomial ℤ, P.natDegree ≤ 10 → P ≠ 0 → P.natDegree = 3 →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

def H2 : Prop :=
  ∀ P : Polynomial ℤ, 10 < P.natDegree → P ≠ 0 → P.natDegree = 3 →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

theorem main : H1 → H2 → OMA.R_oeis_a074270_R1_H2_R1.H1 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a074270_R1_H2_R1_H1_R1
