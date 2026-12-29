-- corrects: arxiv-2609.26745
import Mathlib

/-!
# Kusner's conjecture: Willmore energy of immersed Klein bottles in the 3-sphere

Source: https://arxiv.org/abs/2609.26745 (Bernstein and Ketover), Conjecture 5 (Kusner, 1989):
"The Klein bottle in S^3 of least possible Willmore energy is the Lawson Klein bottle τ_{1,2}."
Credit: corrects the first edition of this statement (no author named in it); the formulas for the
mean curvature and the area are taken from it.

What was wrong with the former edition. It stated Conjecture 4 of the source, the inequality for
Möbius bands spanning a great circle. The source says that this would imply Kusner's conjecture
only for Klein bottles that contain a great circle and are symmetric about it. `main` is now about
all immersed Klein bottles.

The Klein bottle is the plane modulo (u,v) ↦ (u+π,-v) and (u,v) ↦ (u,v+2π); a fundamental domain
is 0 ≤ u ≤ π, -π ≤ v ≤ π. Every immersion of a Klein bottle is, after a diffeomorphism, given by
a map of the plane invariant under these two transformations. Immersions are of class C²; the
inequality for smooth ones is equivalent, by approximation.

The mean curvature vector is the trace of the second fundamental form.
We take the metric trace of the ambient second derivatives and remove its
components along the position vector and the surface tangent plane.
Its norm is 2H, hence the division by 4.

The Lawson immersion is minimal, so its Willmore energy equals its area. In these coordinates its
metric is diag(4 cos² v + sin² v, 1). `lawsonArea` is the area of the Möbius band |v| ≤ π/2, which
is half of the Klein bottle, so the bound is `2 * lawsonArea` (about 9.69 π).
-/

namespace OMA.S_arxiv_2609_26745_c2

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Lift := ℝ → ℝ → Ambient

noncomputable def du (f : Lift) (u v : ℝ) : Ambient :=
  deriv (fun t => f t v) u

noncomputable def dv (f : Lift) (u v : ℝ) : Ambient :=
  deriv (f u) v

noncomputable def dot (x y : Ambient) : ℝ := inner ℝ x y

noncomputable def metricDet (f : Lift) (u v : ℝ) : ℝ :=
  let a := du f u v
  let b := dv f u v
  dot a a * dot b b - (dot a b) ^ 2

/-- `f` is the lift to the plane of a C² immersion of the Klein bottle into the unit sphere. -/
def IsKleinBottle (f : Lift) : Prop :=
  ContDiff ℝ 2 (Function.uncurry f) ∧
  ∀ u v : ℝ, f (u + Real.pi) (-v) = f u v ∧ f u (v + 2 * Real.pi) = f u v ∧
    ‖f u v‖ = 1 ∧ 0 < metricDet f u v

noncomputable def meanCurvature (f : Lift) (u v : ℝ) : Ambient :=
  let a := du f u v
  let b := dv f u v
  let e := dot a a
  let g := dot b b
  let h := dot a b
  let D := metricDet f u v
  let uu := deriv (fun t => du f t v) u
  let uv := deriv (du f u) v
  let vv := deriv (dv f u) v
  let trace := (g / D) • uu - (2 * h / D) • uv + (e / D) • vv
  let alongA := (g * dot trace a - h * dot trace b) / D
  let alongB := (e * dot trace b - h * dot trace a) / D
  trace - dot trace (f u v) • f u v - alongA • a - alongB • b

noncomputable def willmore (f : Lift) : ℝ :=
  ∫ u in 0..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    (1 + ‖meanCurvature f u v‖ ^ 2 / 4) * Real.sqrt (metricDet f u v)

/-- Area of the Lawson Möbius band, half of the area of the Lawson Klein bottle. -/
noncomputable def lawsonArea : ℝ :=
  Real.pi * ∫ v in (-Real.pi / 2)..(Real.pi / 2),
    Real.sqrt (4 * Real.cos v ^ 2 + Real.sin v ^ 2)

/-- Kusner's conjecture. -/
theorem main : ∀ f : Lift, IsKleinBottle f → 2 * lawsonArea ≤ willmore f := by
  sorry

end OMA.S_arxiv_2609_26745_c2
