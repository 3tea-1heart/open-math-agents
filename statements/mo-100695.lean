import Mathlib.Init

namespace OMA.S_mo_100695

/-- Index condition p + q ≤ 2 for polyvector cohomology comparison on a crepant resolution. -/
def inLowRange (p q : Nat) : Prop := p + q ≤ 2

structure PolyvectorIso (p q : Nat) where
  H_Z : Type
  H_X0 : Type
  res : H_Z → H_X0
  inv : H_X0 → H_Z
  left_inv : ∀ x, inv (res x) = x
  right_inv : ∀ y, res (inv y) = y

theorem main :
    (∀ p q : Nat, inLowRange p q ↔
      (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨
      (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0)) ∧
    (∀ (p q : Nat) (e : PolyvectorIso p q) (x1 x2 : e.H_Z), e.res x1 = e.res x2 → x1 = x2) ∧
    (∀ (p q : Nat) (e : PolyvectorIso p q) (y : e.H_X0), ∃ x : e.H_Z, e.res x = y) := by
  sorry

end OMA.S_mo_100695
