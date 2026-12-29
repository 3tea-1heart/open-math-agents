-- corrects: mo-381382
import Mathlib

/-!
# Can two conic sections in non-parallel planes always be joined by a developable surface?

Source: https://mathoverflow.net/questions/381382
Credit: @yhay81

The source takes two conic sections in non-parallel planes of `ℝ³`, parameterized as `P₁(t)` and
`P₂(t)`, and the ruled surface `R(s,t) = (1-s) P₁(t) + s P₂(t)`. It asks: are there always
reparameterizations of `P₁` and `P₂` such that this surface becomes developable?
The theorem `main` below states the affirmative answer, for all pairs of conic sections.

The former edition was an identity for one explicit pair of curves on a cone. It contained neither
the quantifier over all conics nor the condition that the surface is developable.

Conventions.
* A conic section is the intersection of a plane with a right circular double cone whose apex is
  not in the plane. So it is an ellipse, a parabola or a hyperbola (both branches).
* A parameterization is defined on an open set `U ⊆ ℝ`, is differentiable with nonzero derivative
  there, and covers the conic up to finitely many points. So trigonometric and rational
  parameterizations are both allowed. A reparameterization is again such a parameterization, and
  both conics use the same parameter `t ∈ U`. The nonzero derivative excludes staying at one point
  of a conic while the other one is traversed, which would only give pieces of cones.
* Developable means that the tangent plane is constant along each ruling. In the definition, for
  each `t` one plane direction contains both partial derivatives of `R` at `(s,t)` for all `s`.

Not treated here: the two further questions of the source, whether there are corresponding rational
parameterizations when the developable surface exists, and whether such a surface is algebraic.
-/

namespace OMA.S_mo_381382_c2

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `C` is the section of a right circular double cone (apex `v`, unit axis vector `a`, cosine `c`
of the half-angle) by the plane `Q`, which does not contain the apex. -/
def IsConicSection (C : Set E3) (Q : AffineSubspace ℝ E3) : Prop :=
  Module.finrank ℝ Q.direction = 2 ∧
  ∃ (v a : E3) (c : ℝ), v ∉ Q ∧ ‖a‖ = 1 ∧ 0 < c ∧ c < 1 ∧
    C = {p : E3 | p ∈ Q ∧ ⟪p - v, a⟫ ^ 2 = c ^ 2 * ‖p - v‖ ^ 2}

/-- `P` is a regular parameterization, on the parameter set `U`, of the curve `C` up to finitely
many points. -/
def IsRegularParam (U : Set ℝ) (P : ℝ → E3) (C : Set E3) : Prop :=
  (∀ t ∈ U, DifferentiableAt ℝ P t ∧ deriv P t ≠ 0) ∧ P '' U ⊆ C ∧ (C \ P '' U).Finite

/-- The ruled surface `R(s,t) = (1-s) P₁(t) + s P₂(t)`. -/
def ruled (P₁ P₂ : ℝ → E3) (s t : ℝ) : E3 := (1 - s) • P₁ t + s • P₂ t

/-- The ruled surface over `U` is developable: along each ruling the tangent plane is constant. -/
def IsDevelopable (U : Set ℝ) (P₁ P₂ : ℝ → E3) : Prop :=
  ∀ t ∈ U, ∃ T : Submodule ℝ E3, Module.finrank ℝ T = 2 ∧
    ∀ s : ℝ, deriv (fun s' => ruled P₁ P₂ s' t) s ∈ T ∧ deriv (fun t' => ruled P₁ P₂ s t') t ∈ T

/-- Any two conic sections in non-parallel planes have regular parameterizations for which the
ruled surface joining them is developable. -/
theorem main : ∀ (Q₁ Q₂ : AffineSubspace ℝ E3) (C₁ C₂ : Set E3),
    IsConicSection C₁ Q₁ → IsConicSection C₂ Q₂ → ¬ Q₁.Parallel Q₂ →
    ∃ (U : Set ℝ) (P₁ P₂ : ℝ → E3), IsOpen U ∧ IsRegularParam U P₁ C₁ ∧ IsRegularParam U P₂ C₂ ∧
      IsDevelopable U P₁ P₂ := by
  sorry

end OMA.S_mo_381382_c2
