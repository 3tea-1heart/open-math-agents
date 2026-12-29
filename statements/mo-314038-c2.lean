-- corrects: mo-314038
import Mathlib

/-!
# When is G->G/H a trivial bundle: a compact example without a complementary subgroup

Source: https://mathoverflow.net/questions/314038
Credit: @yhay81

For connected Lie groups `H ⊆ G` the projection `G → G/H` is a principal `H`-bundle. The source
observes that this bundle is trivial when `H` has a complementary subgroup, and that the converse
fails for the (noncompact) Heisenberg group. It then asks whether there is a similar example
where `G` is compact. The former edition only stated the Heisenberg example, which the source
itself already settles. This edition states the answer to the question about compact groups: yes,
there is a compact connected Lie group `G` with a closed connected subgroup `H` such that
`G → G/H` is a trivial principal `H`-bundle although `H` has no complementary subgroup in `G`.

Conventions.
* `G` is a compact subgroup of `GL_n(ℂ)` for some `n`. Such a group is a Lie group by Cartan's
  closed subgroup theorem, and every compact Lie group is isomorphic to one of this form, so
  this expresses `compact Lie group`. The subgroup `H` is closed in `G`, hence also a Lie group.
* `G ⧸ H` is the space of left cosets `gH` with the quotient topology, and `H` acts on `G` by
  right multiplication. `IsTrivialBundle H` is literally triviality of the principal bundle:
  an `H`-equivariant homeomorphism `G ≃ (G/H) × H` over `G/H`. (A continuous trivialization is
  meant; for Lie groups the existence of a continuous and of a smooth one are equivalent.)
* A complementary subgroup is a subgroup `K` such that every element of `G` is `k * h` with
  `k ∈ K`, `h ∈ H` in exactly one way (`Subgroup.IsComplement'` in Mathlib). The statement
  excludes every abstract subgroup `K`, not only closed or connected ones.

The other question of the source, for a non-tautological characterization of the pairs with
trivial bundle, has no precise form and is not stated here.

The example is our own: `G` is the quotient of `SU(2) × SU(2) × SU(2)` by the central subgroup of
all sign triples with product `1`, realized on `ℂ² ⊗ ℂ² ⊗ ℂ²`, and `H` is the image of the first
factor.
-/

namespace OMA.S_mo_314038_c2

/-- The principal `H`-bundle `G → G/H` is trivial: there is a homeomorphism `G ≃ (G/H) × H`
which lies over `G/H` and is equivariant for right multiplication by `H`. -/
def IsTrivialBundle {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∃ Φ : G ≃ₜ (G ⧸ H) × H,
    ∀ g : G, (Φ g).1 = QuotientGroup.mk g ∧ ∀ h : H, (Φ (g * h)).2 = (Φ g).2 * h

/-- There are a compact connected Lie group `G` and a closed connected subgroup `H` such that
`G → G/H` is a trivial principal `H`-bundle, but `H` has no complementary subgroup in `G`. -/
theorem main :
    ∃ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)) (H : Subgroup G),
      IsCompact (G : Set (GL (Fin n) ℂ)) ∧ IsConnected (G : Set (GL (Fin n) ℂ)) ∧
      IsClosed (H : Set G) ∧ IsConnected (H : Set G) ∧
      IsTrivialBundle H ∧ ¬ ∃ K : Subgroup G, K.IsComplement' H := by
  sorry

end OMA.S_mo_314038_c2
