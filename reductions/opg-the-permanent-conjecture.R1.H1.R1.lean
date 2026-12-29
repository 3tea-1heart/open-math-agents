import OMAReductions.R_opg_the_permanent_conjecture_R1

/-!
Split H1 by Nat.card F ≤ 10 vs 10 < Nat.card F.
-/

namespace OMA.R_opg_the_permanent_conjecture_R1_H1_R1

open scoped BigOperators Matrix
open Matrix Finset
open Equiv Finset

def H1 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 5], Nat.card F ≤ 10 → ∀ (n : ℕ), 4 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [CharP F 5], 10 < Nat.card F → ∀ (n : ℕ), 4 ≤ n → ∀ A : Matrix (Fin n) (Fin n) F, IsUnit A.det →
      ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R1.H1 := by
  intro h1 h2 F _ _ _
  by_cases h : Nat.card F ≤ 10
  · exact h1 F h
  · exact h2 F (Nat.lt_of_not_ge h)

end OMA.R_opg_the_permanent_conjecture_R1_H1_R1
