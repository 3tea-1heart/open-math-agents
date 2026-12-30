import Mathlib.Init

/-!
# What are algebraic systems and algebraic closure as defined by Kenjiro Shoda?

Source: https://mathoverflow.net/questions/283095

Partial formalization of the universal-algebraic closure operator
(extensivity, monotonicity, idempotence) characterizing generated
subsystems / algebraic closures in Shoda's sense.
-/

namespace OMA.S_mo_283095

/-- Subset inclusion on predicates. -/
def Sub {α : Type} (A B : α → Prop) : Prop :=
  ∀ x, A x → B x

/-- A closure operator on subsets of `α`. -/
structure ClosureOp (α : Type) where
  cl : (α → Prop) → (α → Prop)
  ext : ∀ A, Sub A (cl A)
  mono : ∀ A B, Sub A B → Sub (cl A) (cl B)
  idem : ∀ A, Sub (cl (cl A)) (cl A)

/-- Core universal-algebraic properties of a closure operator:
1. `cl (A ∩ B) ⊆ cl A ∩ cl B`.
2. Any fixed point `B` (`cl B ⊆ B`) containing `A` contains `cl A` (least closed superset).
3. Fixed points are closed under arbitrary intersections. -/
theorem main :
    ∀ (α : Type) (C : ClosureOp α),
      (∀ A B, Sub (C.cl (fun x => A x ∧ B x)) (fun x => C.cl A x ∧ C.cl B x)) ∧
      (∀ A B, Sub A B → Sub (C.cl B) B → Sub (C.cl A) B) ∧
      (∀ (ι : Type) (F : ι → α → Prop),
        (∀ i, Sub (C.cl (F i)) (F i)) →
        Sub (C.cl (fun x => ∀ i, F i x)) (fun x => ∀ i, F i x)) := by
  sorry

end OMA.S_mo_283095
