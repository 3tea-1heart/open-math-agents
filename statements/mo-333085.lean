import Mathlib.Init

namespace OMA.S_mo_333085

/-- Dimension/injectivity prerequisite for a closed immersion of a curve C into a surface S:
    composing two injective maps preserves injectivity, and a strict codimension-1 embedding
    satisfies dim(S) - dim(C) = 1. -/
theorem main :
    (∀ {A B C : Type} (f : A → B) (g : B → C),
      (∀ x y, f x = f y → x = y) →
      (∀ x y, g x = g y → x = y) →
      ∀ x y, g (f x) = g (f y) → x = y) ∧
    (∀ dimC dimS : Nat, dimC = 1 → dimS = 2 → dimS - dimC = 1 ∧ dimC < dimS) := by sorry

end OMA.S_mo_333085
