-- corrects: mo-456270
import Mathlib

/-!
# No local H¹ estimate for vector potentials, uniformly over Lipschitz subregions

Source: https://mathoverflow.net/questions/456270
Credit: @yhay81

The question. Let Ω ⊂ ℝ³ be a simply connected Lipschitz domain. A divergence free field w ∈ L²(Ω)
has a vector potential v ∈ H¹(Ω), curl v = w, with ‖v‖_{H¹(Ω)} ≤ C ‖w‖_{L²(Ω)} (quoted by the asker
as well known). Do these v and w also satisfy ‖v‖_{H¹(ω)} ≤ C' ‖w‖_{L²(ω)} on every Lipschitz
subregion ω ⊂ Ω, with C' independent of ω (it may depend on Ω)?

The answer stated here is no, for every such Ω and for every choice of the potential: there is a
divergence free w ∈ L²(Ω), which has a potential in H¹(Ω), such that for every potential v ∈ H¹(Ω)
of w and every constant C' the estimate fails on some Lipschitz subregion ω ⊂ Ω. The field w does
not depend on v or C'. This is the only question in the source.

Idea of the proof. The estimate on small balls would force v = 0 almost everywhere outside the support
of w. For w supported in a ring, with nonzero flux through its cross section, this contradicts Stokes.

The former edition stated a derivative formula and a pointwise inequality for the single function
1 + x². It contained no domain, no L² or H¹ norm, and only one potential of one field.

Conventions.
* The potential v is a potential on all of Ω, fixed before ω is chosen, as in the source.
* A Lipschitz domain is a nonempty connected open set which near each boundary point is, in suitable
  orthonormal coordinates, the region above the graph of a Lipschitz function. Boundedness of Ω is
  not assumed, so the result covers bounded and unbounded Ω; the subregion ω found is bounded.
* H¹(Ω) is given by v ∈ L²(Ω) with weak partial derivatives G 0, G 1, G 2 ∈ L²(Ω); the norm on ω is
  the square root of the integral over ω of |v|² + |∇v|². Curl and divergence are taken weakly.
-/

namespace OMA.S_mo_456270_c2

open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The `j`-th partial derivative of a scalar function. -/
noncomputable def pd (j : Fin 3) (φ : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- Smooth functions with compact support inside `Ω`. -/
def IsTest (Ω : Set Space) (φ : Space → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Lipschitz domain: open, connected, nonempty, and near each boundary point `p` equal to the region
above a Lipschitz graph in a direction `u`; here `x - ⟪u, x⟫ u` is the projection of `x` onto the
plane orthogonal to `u`. -/
def IsLipschitzDomain (Ω : Set Space) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ u : Space, ‖u‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∃ (L : NNReal) (γ : Space → ℝ), LipschitzWith L γ ∧
        ∀ x ∈ Metric.ball p r, (x ∈ Ω ↔ γ (x - inner ℝ u x • u) < inner ℝ u x)

/-- `w` is weakly divergence free in `Ω`. -/
def IsDivFree (Ω : Set Space) (w : Space → Space) : Prop :=
  ∀ φ, IsTest Ω φ → ∫ x in Ω, ∑ i, w x i * pd i φ x = 0

/-- `v ∈ H¹(Ω)` with weak partial derivatives `G j = ∂_j v`. -/
def IsH1 (Ω : Set Space) (v : Space → Space) (G : Fin 3 → Space → Space) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ (∀ j, MemLp (G j) 2 (volume.restrict Ω)) ∧
    ∀ φ, IsTest Ω φ → ∀ i j, ∫ x in Ω, v x i * pd j φ x = - ∫ x in Ω, G j x i * φ x

/-- The curl of `v`, written with the partial derivatives `G j = ∂_j v`. -/
noncomputable def curl (G : Fin 3 → Space → Space) (x : Space) : Space :=
  !₂[G 1 x 2 - G 2 x 1, G 2 x 0 - G 0 x 2, G 0 x 1 - G 1 x 0]

/-- `v ∈ H¹(Ω)`, with weak partial derivatives `G`, is a vector potential of `w` in `Ω`. -/
def IsPotential (Ω : Set Space) (w v : Space → Space) (G : Fin 3 → Space → Space) : Prop :=
  IsH1 Ω v G ∧ ∀ᵐ x ∂(volume.restrict Ω), curl G x = w x

/-- The `L²(ω)` norm of `w`. -/
noncomputable def l2Norm (ω : Set Space) (w : Space → Space) : ℝ :=
  Real.sqrt (∫ x in ω, ‖w x‖ ^ 2)

/-- The `H¹(ω)` norm of `v`, whose weak partial derivatives are `G`. -/
noncomputable def h1Norm (ω : Set Space) (v : Space → Space) (G : Fin 3 → Space → Space) : ℝ :=
  Real.sqrt (∫ x in ω, (‖v x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2))

theorem main : ∀ Ω : Set Space, IsLipschitzDomain Ω → SimplyConnectedSpace Ω →
    ∃ w : Space → Space, MemLp w 2 (volume.restrict Ω) ∧ IsDivFree Ω w ∧
      (∃ v G, IsPotential Ω w v G) ∧
      ∀ v G, IsPotential Ω w v G → ∀ C' : ℝ,
        ∃ ω ⊆ Ω, IsLipschitzDomain ω ∧ Bornology.IsBounded ω ∧
          C' * l2Norm ω w < h1Norm ω v G := by
  sorry

end OMA.S_mo_456270_c2
