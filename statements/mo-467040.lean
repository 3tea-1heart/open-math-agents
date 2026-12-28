import Mathlib.Init

namespace OMA.S_mo_467040

/-- Minimal commutative ring structure supporting the Zariski spectrum construction
central to Hakim's *Topos annelés et schémas relatifs*. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero

/-- Power in a `CRing`. -/
def pow {R : Type} (C : CRing R) (a : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul a (pow C a n)

/-- Prime ideal predicate on a `CRing` (proper ideal with prime complement). -/
def isPrime {R : Type} (C : CRing R) (P : R → Prop) : Prop :=
  P C.zero ∧
  ¬ P C.one ∧
  (∀ a b, P a → P b → P (C.add a b)) ∧
  (∀ a b, P a → P b → False ∨ P (C.mul a b)) ∧
  (∀ a b, P (C.mul a b) → P a ∨ P b) ∧
  (∀ a b, P a → P (C.mul a b))

/-- Basic Zariski open set `D(f) = { P prime | f ∉ P }`. -/
def basicOpen {R : Type} (C : CRing R) (f : R) : (R → Prop) → Prop :=
  fun P => isPrime C P ∧ ¬ P f

/-- The fundamental lattice laws for basic Zariski opens `D(f)` in a commutative ring:
`D(1) = Spec(R)`, `D(0) = ∅`, `D(f·g) = D(f) ∩ D(g)`, `D(f^n) = D(f)` for `n ≥ 1`,
and `D(f + g) ⊆ D(f) ∪ D(g)`. -/
theorem main :
    ∀ (R : Type) (C : CRing R),
      (∀ P, basicOpen C C.one P ↔ isPrime C P) ∧
      (∀ P, ¬ basicOpen C C.zero P) ∧
      (∀ f g P, basicOpen C (C.mul f g) P ↔ basicOpen C f P ∧ basicOpen C g P) ∧
      (∀ f n P, 1 ≤ n → (basicOpen C (pow C f n) P ↔ basicOpen C f P)) ∧
      (∀ f g P, basicOpen C (C.add f g) P → basicOpen C f P ∨ basicOpen C g P) := by sorry

end OMA.S_mo_467040
