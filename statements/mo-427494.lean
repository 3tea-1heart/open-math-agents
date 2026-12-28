import Mathlib.Init

/-!
# Request for a paper by Wightman and Gårding

Source: https://mathoverflow.net/questions/427494

Partial formalization of the algebraic linearity properties of operator-valued
distributions `φ : V → W` between additive abelian groups (preserving zero,
addition, and negation).
-/

namespace OMA.S_mo_427494

structure AddGrp (A : Type) where
  add : A → A → A
  zero : A
  neg : A → A
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_right_neg : ∀ a, add a (neg a) = zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)

def IsAddHom {V W : Type} (gV : AddGrp V) (gW : AddGrp W) (φ : V → W) : Prop :=
  ∀ u v, φ (gV.add u v) = gW.add (φ u) (φ v)

theorem main :
    ∀ (V W : Type) (gV : AddGrp V) (gW : AddGrp W) (φ : V → W),
      IsAddHom gV gW φ →
      (φ gV.zero = gW.zero) ∧ (∀ v, φ (gV.neg v) = gW.neg (φ v)) := by
  sorry

end OMA.S_mo_427494
