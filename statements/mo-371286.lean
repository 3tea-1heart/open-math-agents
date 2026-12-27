import Mathlib.Init

/-!
# What is a Shimura variety?

Source: https://mathoverflow.net/questions/371286

Partial formalization of the double-coset quotient structure
`G(ℚ) \ (X × G(𝔸_f)) / K` defining the complex points of a Shimura variety:
for commuting left `G`-action and right `K`-action on a set `X`, the double
coset relation `x ~ g • x • k` is an equivalence relation, and any subgroup
inclusion `K' ⊆ K` induces a canonical well-defined map on equivalence classes.
-/

namespace OMA.S_mo_371286

structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Commuting left `G`-action and right `K`-action on `X`. -/
structure BiAction {G K : Type} (gG : Grp G) (gK : Grp K) (X : Type) where
  lact : G → X → X
  ract : X → K → X
  lact_one : ∀ x, lact gG.one x = x
  lact_mul : ∀ a b x, lact (gG.mul a b) x = lact a (lact b x)
  ract_one : ∀ x, ract x gK.one = x
  ract_mul : ∀ x a b, ract x (gK.mul a b) = ract (ract x a) b
  comm : ∀ a x b, lact a (ract x b) = ract (lact a x) b

/-- Double-coset equivalence relation restricted to a subgroup predicate `SubK`. -/
def DoubleCosetRel {G K X : Type} {gG : Grp G} {gK : Grp K}
    (act : BiAction gG gK X) (SubK : K → Prop) (x y : X) : Prop :=
  ∃ g k, SubK k ∧ y = act.ract (act.lact g x) k

theorem main :
    (∀ (G K X : Type) (gG : Grp G) (gK : Grp K) (act : BiAction gG gK X)
      (SubK : K → Prop),
      SubK gK.one →
      (∀ k₁ k₂, SubK k₁ → SubK k₂ → SubK (gK.mul k₁ k₂)) →
      (∀ k, SubK k → SubK (gK.inv k)) →
      (∀ x, DoubleCosetRel act SubK x x) ∧
      (∀ x y, DoubleCosetRel act SubK x y → DoubleCosetRel act SubK y x) ∧
      (∀ x y z, DoubleCosetRel act SubK x y → DoubleCosetRel act SubK y z →
        DoubleCosetRel act SubK x z)) ∧
    (∀ (G K X : Type) (gG : Grp G) (gK : Grp K) (act : BiAction gG gK X)
      (SubK₁ SubK₂ : K → Prop),
      (∀ k, SubK₁ k → SubK₂ k) →
      ∀ x y, DoubleCosetRel act SubK₁ x y → DoubleCosetRel act SubK₂ x y) := by
  sorry

end OMA.S_mo_371286
