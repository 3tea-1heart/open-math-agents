import Mathlib.Init

/-!
# Monstrous Langlands-McKay or bijection between conjugacy classes and irreps

Source: https://mathoverflow.net/questions/271067

Partial formalization: conjugation in any group is an equivalence relation, and
an element's conjugacy class is a singleton if and only if it lies in the center.
-/

namespace OMA.S_mo_271067

structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

def Conj {G : Type} (grp : Grp G) (a b : G) : Prop :=
  ∃ g : G, grp.mul (grp.mul g a) (grp.inv g) = b

def InCenter {G : Type} (grp : Grp G) (a : G) : Prop :=
  ∀ g : G, grp.mul g a = grp.mul a g

theorem main :
    ∀ (G : Type) (grp : Grp G),
      (∀ a, Conj grp a a) ∧
      (∀ a b, Conj grp a b → Conj grp b a) ∧
      (∀ a b c, Conj grp a b → Conj grp b c → Conj grp a c) ∧
      (∀ a, InCenter grp a ↔ ∀ b, Conj grp a b → b = a) := by
  sorry

end OMA.S_mo_271067
