import Mathlib.Init

/-!
# Harrington's notes on McLaughlin / Arithmetically incomparable singletons

Source: https://mathoverflow.net/questions/452404

Partial formalization of the order-theoretic structure of reducibility
preorders and pairwise incomparability (antichains of arithmetic degrees).
-/

namespace OMA.S_mo_452404

/-- Strict incomparability with respect to a reducibility relation `le`. -/
def incomp {α : Type} (le : α → α → Prop) (x y : α) : Prop :=
  ¬le x y ∧ ¬le y x

/-- Reducibility equivalence (same degree). -/
def degEq {α : Type} (le : α → α → Prop) (x y : α) : Prop :=
  le x y ∧ le y x

/-- Structural properties of incomparability for any preorder (reflexive, transitive):
1. Incomparability is symmetric.
2. Incomparability is irreflexive.
3. Incomparability is invariant under degree equivalence. -/
theorem main :
    (∀ (α : Type) (le : α → α → Prop) (x y : α),
      incomp le x y → incomp le y x) ∧
    (∀ (α : Type) (le : α → α → Prop),
      (∀ x, le x x) → ∀ x, ¬incomp le x x) ∧
    (∀ (α : Type) (le : α → α → Prop),
      (∀ x y z, le x y → le y z → le x z) →
      ∀ x x' y, degEq le x x' → incomp le x y → incomp le x' y) := by
  sorry

end OMA.S_mo_452404
