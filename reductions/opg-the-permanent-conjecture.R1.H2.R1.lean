import OMAReductions.R_opg_the_permanent_conjecture_R1

/-!
Split H2 by Nat.card F ≤ 10 vs 10 < Nat.card F.
-/

namespace OMA.R_opg_the_permanent_conjecture_R1_H2_R1

open scoped BigOperators Matrix
open Matrix Finset
open Equiv Finset

def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p], Nat.card F ≤ 10 → p.Prime → 7 ≤ p →
    ∀ (n : ℕ), 4 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p], 10 < Nat.card F → p.Prime → 7 ≤ p →
    ∀ (n : ℕ), 4 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R1.H2 := by
  intro h1 h2 F _ _ p _
  by_cases h : Nat.card F ≤ 10
  · exact h1 F p h
  · exact h2 F p (Nat.lt_of_not_ge h)

end OMA.R_opg_the_permanent_conjecture_R1_H2_R1
