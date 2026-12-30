-- corrects: mo-181824
import Mathlib

/-!
# Symmetry on a sphere: does the area condition force axial symmetry?

Source: https://mathoverflow.net/questions/181824
Credit: @yhay81

The source takes a smooth function `u` on the sphere `S^2` and supposes that there is `C > 0` such that,
for all `R` in `SO(3)`, every nonempty connected component of `{x | u x > u (R x)}` has area at least
`C`. It asks: does this condition necessarily imply that `u` is axially symmetric?

`main` states this implication. The accompanying Lean file refutes it, with the function
`u (x, y, z) = x^2 + 2 y^2 + 3 z^2`.

The former edition compared two linear functions `inner a x` and `inner b x`; it contained neither the
hypothesis on components and areas nor the conclusion on axial symmetry.

Conventions. `S^2` is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, and smooth means `C^∞` for its
manifold structure in Mathlib. Area is the surface measure `volume.toSphere`. A rotation is a linear
isometry of determinant one. `u` is axially symmetric when some point `a` of the sphere has the
property that `u` is invariant under all rotations fixing `a`.

Not treated: the follow-up question of the source, whether a weaker notion of symmetry can be deduced.
-/

open MeasureTheory
open scoped Manifold ContDiff

namespace OMA.S_mo_181824_c2

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S^2`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

/-- The rotation group `SO(3)`: linear isometries of determinant one. -/
abbrev SO3 : Type := {R : E3 ≃ₗᵢ[ℝ] E3 // LinearMap.det (R.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1}

/-- The action of a rotation on the sphere. -/
noncomputable def rot (R : SO3) (x : S2) : S2 := ⟨R.1 x.1, by simp⟩

/-- The surface area measure of the unit sphere. -/
noncomputable def area : Measure S2 := (volume : Measure E3).toSphere

/-- There is `C > 0` such that for every rotation `R`, each connected component of the set
`{x | u x > u (R x)}` (the component of any of its points `x`) has area at least `C`. -/
def LargeComponents (u : S2 → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : SO3, ∀ x ∈ {y : S2 | u y > u (rot R y)},
    ENNReal.ofReal C ≤ area (connectedComponentIn {y : S2 | u y > u (rot R y)} x)

/-- `u` is invariant under all rotations about some axis, given by a point `a` of the sphere. -/
def AxiallySymmetric (u : S2 → ℝ) : Prop :=
  ∃ a : S2, ∀ R : SO3, rot R a = a → ∀ x : S2, u (rot R x) = u x

theorem main : ∀ u : S2 → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u →
    LargeComponents u → AxiallySymmetric u := by
  sorry

end OMA.S_mo_181824_c2
