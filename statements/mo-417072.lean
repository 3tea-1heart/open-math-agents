import Mathlib.Init

/-!
# Analogies to the chromatic layers of the sphere spectrum

Source: https://mathoverflow.net/questions/417072

Partial formalization capturing the basic algebraic structure of a descending
normal subgroup filtration (modeling the ramification filtration of an absolute
Galois group): for any decreasing sequence `G_0 ⊇ G_1 ⊇ G_2 ⊇ ...` of normal
subgroups of a group `G`, the intersection `⋂_n G_n` is a normal subgroup, and
`G_m ⊆ G_n` whenever `n ≤ m`.
-/

namespace OMA.S_mo_417072

structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

def IsNormalSubgroup {G : Type} (g : Grp G) (N : G → Prop) : Prop :=
  N g.one ∧
  (∀ a b, N a → N b → N (g.mul a b)) ∧
  (∀ a, N a → N (g.inv a)) ∧
  (∀ x a, N a → N (g.mul (g.mul x a) (g.inv x)))

/-- A descending filtration of normal subgroups indexed by `ℕ`. -/
structure DescNormalFilt {G : Type} (g : Grp G) where
  step : Nat → G → Prop
  is_normal : ∀ n, IsNormalSubgroup g (step n)
  desc : ∀ n x, step (n + 1) x → step n x

theorem main :
    (∀ (G : Type) (g : Grp G) (F : DescNormalFilt g) (n m : Nat),
      n ≤ m → ∀ x, F.step m x → F.step n x) ∧
    (∀ (G : Type) (g : Grp G) (F : DescNormalFilt g),
      IsNormalSubgroup g (fun x => ∀ n, F.step n x)) := by
  sorry

end OMA.S_mo_417072
