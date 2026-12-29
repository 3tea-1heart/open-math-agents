import OMAReductions.R_mo_191526_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_mo_191526_R1_H1_R1

open OMA.S_mo_191526
open Finset
open scoped symmDiff BigOperators Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ 10 → Fintype.card V = 196 →
    ¬ ∃ A : Matrix (Fin 49 ⊕ V) (Fin 49 ⊕ V) ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (A * A) i j = (if i = j then 39 else 0) + 13 - 10 * A i j) ∧
      (∀ x y : Fin 49, A (.inl x) (.inl y) = 0)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 10 < Fintype.card V → Fintype.card V = 196 →
    ¬ ∃ A : Matrix (Fin 49 ⊕ V) (Fin 49 ⊕ V) ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (A * A) i j = (if i = j then 39 else 0) + 13 - 10 * A i j) ∧
      (∀ x y : Fin 49, A (.inl x) (.inl y) = 0)

theorem main : H1 → H2 → OMA.R_mo_191526_R1.H1 := by
  intro h1 h2 V _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V h
  · exact h2 V (Nat.lt_of_not_ge h)

end OMA.R_mo_191526_R1_H1_R1
