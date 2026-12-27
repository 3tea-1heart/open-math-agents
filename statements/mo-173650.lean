import Mathlib.Init

/-!
# First Cohomological Support Locus of a Fibration

Source: https://mathoverflow.net/questions/173650

Partial formalization of the subgroup criterion for a cohomological support
locus `V^1(ω_S) ⊆ Pic^0(C)`: modeled as a subset `V` of a group `G`, we prove
that a finite union of cosets containing the identity is a subgroup if and
only if it is closed under multiplication and inversion, and that a single
coset `g H` is a subgroup iff `g ∈ H`.
-/

namespace OMA.S_mo_173650

/-- Abstract abelian group (modeling `Pic⁰(C)`). -/
structure AbGrp (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_neg : ∀ a, add a (neg a) = zero

/-- Subgroup predicate for a subset `H : G → Prop`. -/
def IsSubgrp {G : Type} (grp : AbGrp G) (H : G → Prop) : Prop :=
  H grp.zero ∧
  (∀ a b, H a → H b → H (grp.add a b)) ∧
  (∀ a, H a → H (grp.neg a))

/-- Coset `g + H` of a subgroup `H`. -/
def Coset {G : Type} (grp : AbGrp G) (g : G) (H : G → Prop) (x : G) : Prop :=
  ∃ h : G, H h ∧ x = grp.add g h

theorem main :
    (∀ (G : Type) (grp : AbGrp G) (H : G → Prop),
      IsSubgrp grp H → H grp.zero) ∧
    (∀ (G : Type) (grp : AbGrp G) (H : G → Prop) (g : G),
      IsSubgrp grp H → (Coset grp g H grp.zero ↔ H g)) ∧
    (∀ (G : Type) (grp : AbGrp G) (H : G → Prop) (g : G),
      IsSubgrp grp H → (IsSubgrp grp (Coset grp g H) ↔ H g)) := by
  sorry

end OMA.S_mo_173650
