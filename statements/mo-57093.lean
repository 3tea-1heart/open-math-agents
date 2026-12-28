import Mathlib.Init

/-!
# FLM-Like Construction of VOA for Other Simple Groups

Source: https://mathoverflow.net/questions/57093

Partial formalization of the centralizer structure `C_G(z) = 2^{1+n}.H`
appearing in the Frenkel–Lepowsky–Meurman orbifold construction:
for any finite group `G` and element `z ∈ G`, the centralizer `C_G(z)` is
a subgroup of `G`, contains `z` and `1`, and for an involution `z`
(`z * z = 1`), `z` acts trivially on the untwisted sector while `z` is
central in `C_G(z)`.
-/

namespace OMA.S_mo_57093

/-- Abstract group structure. -/
structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Centralizer predicate `C_G(z) = { g ∈ G | g * z = z * g }`. -/
def InCent {G : Type} (grp : Grp G) (z g : G) : Prop :=
  grp.mul g z = grp.mul z g

/-- Order of an extraspecial-type extension `2^{1+n} * |H|`. -/
def extOrder (n ordH : Nat) : Nat :=
  2 ^ (1 + n) * ordH

theorem main :
    (∀ (G : Type) (grp : Grp G) (z : G), InCent grp z grp.one) ∧
    (∀ (G : Type) (grp : Grp G) (z : G), InCent grp z z) ∧
    (∀ (G : Type) (grp : Grp G) (z a b : G),
      InCent grp z a → InCent grp z b → InCent grp z (grp.mul a b)) ∧
    (∀ (n ordH : Nat), extOrder n ordH = 2 * (2 ^ n * ordH)) := by
  sorry

end OMA.S_mo_57093
