-- corrects: mo-446857
import Mathlib

/-!
# A hyperplane orthogonal to a minimal surface of the three-sphere at one point and tangent at another

Source: https://mathoverflow.net/questions/446857
Credit: @yhay81

The source recalls Ros's two-piece property for minimal surfaces in the round three-sphere `S^3`
and hyperplanes of `ℝ^4`, and then asks: if a plane `Π ⊂ ℝ^4` is orthogonal to a minimal surface at
some point `p`, does `Π` meet the surface transversally, or can they be tangent at some other point?

The theorem states that they can be tangent at another point: there are a compact connected embedded
minimal surface `M ⊂ S^3`, a hyperplane `P` of `ℝ^4` through the origin, and two different points
`p, q ∈ M ∩ P` such that `P` is orthogonal to `M` at `p` and tangent to `M` at `q`.

Reading of the source. The displayed question writes `Σ ⊂ ℝ^3` and `plane`. Following the paragraph
before it, and the answer by langlerangle, this is read as `Σ ⊂ S^3` and `hyperplane`. The former
edition used a surface in a coordinate copy of `ℝ^3` inside `ℝ^4` instead of one in `S^3`.

Conventions. `P` is orthogonal to `M` at `p` when the normal line of `P` lies in the tangent plane
of `M` at `p`. `P` is tangent to `M` at `q` when the tangent plane of `M` at `q` lies in `P`, which
for a hyperplane is the failure of transversality at `q`. Minimal means zero mean curvature in `S^3`.

The example, a Clifford torus with a suitable totally geodesic sphere, is from the answer by
langlerangle.
-/

namespace OMA.S_mo_446857_c2

open scoped RealInnerProductSpace ContDiff

/-- Euclidean four-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The partial derivative in the first variable. -/
noncomputable def du (X : ℝ × ℝ → E4) (x : ℝ × ℝ) : E4 := deriv (fun s => X (s, x.2)) x.1

/-- The partial derivative in the second variable. -/
noncomputable def dv (X : ℝ × ℝ → E4) (x : ℝ × ℝ) : E4 := deriv (fun t => X (x.1, t)) x.2

/-- `X`, restricted to the open set `U`, is a smooth regular parametrization of a relatively open
piece of `M`, and a homeomorphism onto that piece. -/
structure IsLocalParam (M : Set E4) (U : Set (ℝ × ℝ)) (X : ℝ × ℝ → E4) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ X U
  regular : ∀ x ∈ U, LinearIndependent ℝ ![du X x, dv X x]
  embedding : Topology.IsEmbedding (fun x : U => X x)
  image : ∃ W : Set E4, IsOpen W ∧ X '' U = M ∩ W

/-- Zero mean curvature in the unit sphere at the parameter `x`: for each vector `n` that is tangent
to the sphere at `X x` and normal to the surface there, the trace of the second fundamental form in
the direction `n` with respect to the first fundamental form vanishes (after multiplication by the
determinant of the first fundamental form). -/
def ZeroMeanCurvatureAt (X : ℝ × ℝ → E4) (x : ℝ × ℝ) : Prop :=
  ∀ n : E4, ⟪n, X x⟫ = 0 → ⟪n, du X x⟫ = 0 → ⟪n, dv X x⟫ = 0 →
    ⟪dv X x, dv X x⟫ * ⟪n, du (du X) x⟫ - 2 * ⟪du X x, dv X x⟫ * ⟪n, du (dv X) x⟫
      + ⟪du X x, du X x⟫ * ⟪n, dv (dv X) x⟫ = 0

/-- `M` is a compact connected smoothly embedded minimal surface in the unit sphere `S^3`. -/
structure IsClosedMinimalSurface (M : Set E4) : Prop where
  subset_sphere : M ⊆ Metric.sphere (0 : E4) 1
  compact : IsCompact M
  connected : IsConnected M
  param : ∀ p ∈ M, ∃ (U : Set (ℝ × ℝ)) (X : ℝ × ℝ → E4),
    IsLocalParam M U X ∧ p ∈ X '' U ∧ ∀ x ∈ U, ZeroMeanCurvatureAt X x

/-- The tangent plane of `M` at `p`: the velocities at `p` of curves in `M` through `p`. -/
def tangentPlane (M : Set E4) (p : E4) : Set E4 :=
  {v | ∃ c : ℝ → E4, (∀ᶠ t in nhds 0, c t ∈ M) ∧ c 0 = p ∧ HasDerivAt c v 0}

theorem main : ∃ (M : Set E4) (P : Submodule ℝ E4) (p q : E4),
    IsClosedMinimalSurface M ∧ Module.finrank ℝ P = 3 ∧
    p ∈ M ∧ p ∈ P ∧ q ∈ M ∧ q ∈ P ∧ p ≠ q ∧
    (∀ n ∈ Pᗮ, n ∈ tangentPlane M p) ∧
    (∀ v ∈ tangentPlane M q, v ∈ P) := by
  sorry

end OMA.S_mo_446857_c2
