import Mathlib.Init

namespace OMA.S_mo_328233

/-- Abstract Galois group action on a structured ring spectrum `R`, preserving `0`, `1`, and `mul`. -/
structure RingAction (G R : Type) where
  zero : R
  one : R
  mul : R → R → R
  act : G → R → R
  act_zero : ∀ g : G, act g zero = zero
  act_one : ∀ g : G, act g one = one
  act_mul : ∀ (g : G) (x y : R), act g (mul x y) = mul (act g x) (act g y)

/-- Fixed-point subobject predicate `R^{hG}` in the discrete model. -/
def isFixed {G R : Type} (A : RingAction G R) (x : R) : Prop :=
  ∀ g : G, A.act g x = x

/-- Statement: the Galois fixed points contain `0` and `1` and are closed under multiplication. -/
theorem main :
    ∀ {G R : Type} (A : RingAction G R),
      isFixed A A.zero ∧
      isFixed A A.one ∧
      (∀ x y : R, isFixed A x → isFixed A y → isFixed A (A.mul x y)) := by
  sorry

end OMA.S_mo_328233
