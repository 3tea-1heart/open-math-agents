import Mathlib.Init

namespace OMA.S_mo_96438

/-- A pointed commutative monoid (an `F₁`-algebra in Deitmar's sense),
    i.e., a commutative monoid with an absorbing zero element `0`. -/
structure F1Alg where
  carrier : Type
  zero : carrier
  one : carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : carrier, mul a b = mul b a
  one_mul : ∀ a : carrier, mul one a = a
  zero_mul : ∀ a : carrier, mul zero a = zero

/-- The "field with one element" `F₁ = {0, 1}` as a pointed commutative monoid. -/
def F1 : F1Alg where
  carrier := Bool
  zero := false
  one := true
  mul := Bool.and
  mul_assoc := Bool.and_assoc
  mul_comm := Bool.and_comm
  one_mul := Bool.true_and
  zero_mul := Bool.false_and

/-- A morphism of `F₁`-algebras preserves `0`, `1`, and multiplication. -/
structure F1Hom (A B : F1Alg) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_mul : ∀ a b : A.carrier, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

/-- A unit in an `F₁`-algebra. -/
def IsUnitF1 (A : F1Alg) (a : A.carrier) : Prop :=
  ∃ b : A.carrier, A.mul a b = A.one

/-- A prime ideal of an `F₁`-algebra `A`. -/
structure PrimeIdeal (A : F1Alg) where
  mem : A.carrier → Prop
  zero_mem : mem A.zero
  one_not_mem : ¬ mem A.one
  ideal_mul : ∀ a b : A.carrier, mem a → mem (A.mul a b)
  prime : ∀ a b : A.carrier, mem (A.mul a b) → mem a ∨ mem b

/-- The affine spectrum `Spec(A)` is the type of prime ideals of `A`. -/
def Spec (A : F1Alg) : Type := PrimeIdeal A

/-- Basic Zariski open set `D(f) = { P ∈ Spec(A) | f ∉ P }`. -/
def BasicOpen (A : F1Alg) (f : A.carrier) : Spec A → Prop :=
  fun P => ¬ P.mem f

/-- The maximal ideal `A \ Aˣ` of a nontrivial `F₁`-algebra. -/
def nonUnits (A : F1Alg) : A.carrier → Prop :=
  fun a => ¬ IsUnitF1 A a

/-- Pointed monoid `F₁[t]`, represented as `Option Nat` with `none = 0` and `some n = t^n`. -/
def F1Poly : F1Alg where
  carrier := Option Nat
  zero := none
  one := some 0
  mul
    | none, _ => none
    | _, none => none
    | some m, some n => some (m + n)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [Nat.add_assoc]
  mul_comm a b := by
    cases a <;> cases b <;> simp [Nat.add_comm]
  one_mul a := by
    cases a <;> simp
  zero_mul a := by
    cases a <;> simp

/-- Laurent monoid `F₁[t, t⁻¹]`, represented as `Option Int` with `none = 0` and `some n = t^n`. -/
def F1Laurent : F1Alg where
  carrier := Option Int
  zero := none
  one := some 0
  mul
    | none, _ => none
    | _, none => none
    | some m, some n => some (m + n)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [Int.add_assoc]
  mul_comm a b := by
    cases a <;> cases b <;> simp [Int.add_comm]
  one_mul a := by
    cases a <;> simp
  zero_mul a := by
    cases a <;> simp

/-- Two-chart gluing model of the projective line `P¹_{F₁}`:
    three points corresponding to `[0:1]`, generic point `[1:1]`, and `[1:0]`. -/
inductive P1Point
  | zero
  | generic
  | infty

/-- Main structural theorem for affine and projective schemes over `F₁`:
    1. `F₁` is initial among `F₁`-algebras (so `Spec(F₁)` is terminal in affine `F₁`-schemes).
    2. `Spec(F₁)` has a unique point `{0}`.
    3. Basic Zariski opens satisfy `D(1) = Spec(A)`, `D(0) = ∅`, and `D(fg) = D(f) ∩ D(g)`.
    4. Every nontrivial affine `F₁`-scheme is local: `A \ Aˣ` is the unique maximal prime ideal.
    5. `Spec(F₁[t, t⁻¹])` has a unique point `{0}` (the generic point where `P¹_{F₁}` glues). -/
theorem main :
    (∀ A : F1Alg, ∃ f : F1Hom F1 A, ∀ g : F1Hom F1 A, g = f) ∧
    (∀ P Q : Spec F1, P = Q) ∧
    (∀ (A : F1Alg) (P : Spec A),
      BasicOpen A A.one P ∧
      ¬ BasicOpen A A.zero P ∧
      ∀ f g : A.carrier,
        BasicOpen A (A.mul f g) P ↔ BasicOpen A f P ∧ BasicOpen A g P) ∧
    (∀ (A : F1Alg), A.zero ≠ A.one →
      ∃ M : Spec A,
        (∀ a : A.carrier, M.mem a ↔ nonUnits A a) ∧
        (∀ P : Spec A, ∀ a : A.carrier, P.mem a → M.mem a)) ∧
    (∀ P Q : Spec F1Laurent, P = Q) := by
  sorry

end OMA.S_mo_96438
