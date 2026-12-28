import OMAReductions.R_oeis_a074270_R1_H2_R2

/-!
Split H1 by A.natDegree ≤ 3 vs 3 < A.natDegree.
-/

namespace OMA.R_oeis_a074270_R1_H2_R2_H1_R1

open scoped BigOperators
open Polynomial
open UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ (A : ℤ[X]), A.natDegree ≤ 3 → Irreducible A →
    (∀ (a : ℤ) (d : ℕ), 0 < d → ¬ A ∣ (X - C a)^d - 1) →
    ∃ x : ℕ, 0 < x ∧ A.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ A.eval (x : ℤ) → p ≤ x

def H2 : Prop :=
  ∀ (A : ℤ[X]), 3 < A.natDegree → Irreducible A →
    (∀ (a : ℤ) (d : ℕ), 0 < d → ¬ A ∣ (X - C a)^d - 1) →
    ∃ x : ℕ, 0 < x ∧ A.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ A.eval (x : ℤ) → p ≤ x

theorem main : H1 → H2 → OMA.R_oeis_a074270_R1_H2_R2.H1 := by
  intro h1 h2 A
  by_cases h : A.natDegree ≤ 3
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_oeis_a074270_R1_H2_R2_H1_R1
