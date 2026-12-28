import Mathlib.Init

namespace OMA.S_mo_447504

/-- Abstract dual-pair model for the commuting actions of `U(2)` and `U(3)` on a tensor space
(such as the Weil representation space underlying the theta lift between `U(2)` and `U(3)`). -/
structure DualPairAction (G H W : Type) where
  actG : G → W → W
  actH : H → W → W
  oneG : G
  oneH : H
  mulG : G → G → G
  mulH : H → H → H
  actG_one : ∀ w : W, actG oneG w = w
  actH_one : ∀ w : W, actH oneH w = w
  actG_mul : ∀ g1 g2 w, actG (mulG g1 g2) w = actG g1 (actG g2 w)
  actH_mul : ∀ h1 h2 w, actH (mulH h1 h2) w = actH h1 (actH h2 w)
  comm : ∀ g h w, actG g (actH h w) = actH h (actG g w)

/-- Predicate that a vector `w ∈ W` is invariant under the subgroup/group `G`. -/
def isGInvariant {G H W : Type} (D : DualPairAction G H W) (w : W) : Prop :=
  ∀ g : G, D.actG g w = w

/-- Statement: in a dual pair `(U(2), U(3))`, the `U(2)`-isotypic/invariant subspace is
preserved by the `U(3)` action, and the induced action satisfies the group-action axioms. -/
theorem main :
    ∀ (G H W : Type) (D : DualPairAction G H W),
      (∀ (h : H) (w : W), isGInvariant D w → isGInvariant D (D.actH h w)) ∧
      (∀ w : W, D.actH D.oneH w = w) ∧
      (∀ (h1 h2 : H) (w : W), D.actH (D.mulH h1 h2) w = D.actH h1 (D.actH h2 w)) := by
  sorry

end OMA.S_mo_447504
