import Mathlib.Init

/-!
# Algebraic cycles and motives in spectral and derived algebraic geometry

Source: https://mathoverflow.net/questions/311149

Partial formalization of `π₀`-truncation functoriality on commutative monoids:
a surjective homomorphism `π : A → B` sends any ideal of `A` to an ideal of `B`
and preserves commutativity.
-/

namespace OMA.S_mo_311149

structure CommMon (M : Type) where
  mul : M → M → M
  one : M
  mul_comm : ∀ a b, mul a b = mul b a

def IsMonHom {A B : Type} (mA : CommMon A) (mB : CommMon B) (f : A → B) : Prop :=
  f mA.one = mB.one ∧ ∀ a b, f (mA.mul a b) = mB.mul (f a) (f b)

def IsIdeal {M : Type} (m : CommMon M) (I : M → Prop) : Prop :=
  ∀ a b, I a → I (m.mul a b)

theorem main :
    ∀ (A B : Type) (mA : CommMon A) (mB : CommMon B) (f : A → B) (I : A → Prop),
      IsMonHom mA mB f →
      (∀ y, ∃ x, f x = y) →
      IsIdeal mA I →
      IsIdeal mB (fun y => ∃ x, I x ∧ f x = y) := by
  sorry

end OMA.S_mo_311149
