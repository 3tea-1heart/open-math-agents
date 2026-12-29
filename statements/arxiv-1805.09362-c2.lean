-- corrects: arxiv-1805.09362
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Condition Q₀ for circle actions on positively curved Alexandrov 3-spaces

Source: John Harvey and Catherine Searle, *Positively curved Riemannian orbifolds and Alexandrov
spaces with circle symmetry in dimension 4*, https://arxiv.org/abs/1805.09362v2, Definitions 1.2
and 1.3 and Section 7.
Formalization: AI-generated, corrected version.
Credit: @samuelmichelich (Codex, gpt-6.2-sol) (original statement); corrected version by the Left to
Solve team.

What changed: the original file states Conjecture 7.3 of the paper (comparison of all extents with
the round model). That conjecture implies the condition the question is about, but is not equivalent
to it as stated, so a counterexample to it would not answer the question. This file states the
condition itself. The definitions of curvature at least 1 and of the orbit distance are unchanged.

The question. A circle action on a closed, orientable, positively curved Alexandrov 4-space satisfies
Condition Q if, at every isolated fixed point, the action on the space of directions `Σ³` satisfies
Condition Q₀. The paper conjectures that this always holds. Such a `Σ³` is a spherical 3-manifold
topologically, has curvature at least 1, and the action on it is isometric and without fixed points;
conversely every such action occurs, on the suspension of `Σ³`. So the question is whether every
such action satisfies Condition Q₀ (Definition 1.2):
(1) `Σ³/T¹` is small, i.e. its 3-extent is at most `π/3`: every triangle has perimeter at most `π`;
(2) the double branched cover of `Σ³/T¹` over any two points of finite isotropy is small;
(3) if there are three components of finite isotropy, then `diam (Σ³/T¹) ≤ π/4`.

Modelling notes.
* "`Σ³` is `S³/Γ`" is expressed by a continuous surjection from the unit 3-sphere whose fibres are
  the orbits of a finite group of orientation-preserving linear isometries acting freely.
* The action on the 4-space is effective in the paper, so the action on `Σ³` is assumed faithful.
  "Finite isotropy" means a nontrivial stabiliser (there are no fixed points).
* The orbit space is not constructed: `orbitDist` is its distance, on representatives.
* The double branched cover over the orbits of `f a` and `f b` is a compact geodesic space `D` with an
  isometric involution `τ` that fixes exactly `a` and `b`, whose quotient metric is that of the orbit
  space, and such that `D` without `a` and `b` is connected (this excludes two copies glued at two
  points).
-/

namespace OMA.S_arxiv_1805_09362_c2

open Set

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- Any two points are joined by a shortest path. -/
def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (g s) (g t) = |s - t|

/-- Curvature at least 1 for a compact three-dimensional Alexandrov space.
The vertex-to-opposite-side comparison uses spherical geodesic interpolation
and is written in terms of cosines. -/
def HasSphericalLowerComparison (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesic X ∧
  (∀ x y : X, dist x y ≤ Real.pi) ∧
  ∀ x y z w : X, 0 < dist x y →
    dist x y + dist y z + dist z x < 2 * Real.pi →
    dist x w + dist w y = dist x y →
    Real.cos (dist z w) * Real.sin (dist x y) ≤
      Real.sin (dist w y) * Real.cos (dist z x) +
      Real.sin (dist x w) * Real.cos (dist z y)

/-- `X` is homeomorphic to `S³/Γ` for a finite `Γ` in `SO(4)` acting freely on the sphere: the
compact sphere maps onto `X`, and the fibres are the orbits of `Γ`. -/
def IsSphericalManifold (X : Type*) [MetricSpace X] : Prop :=
  ∃ (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → X),
    Finite Γ ∧
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) ∧
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) ∧
    Continuous π ∧ Function.Surjective π ∧
    ∀ x y : Sphere, π x = π y ↔ ∃ g : Γ, g.val x.val = y.val

/-- The distance between the orbits of `x` and `y`. -/
noncomputable def orbitDist {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) : ℝ :=
  sInf (Set.range fun t : Circle => dist x (t • y))

/-- The point `x` has nontrivial isotropy. -/
def HasIsotropy {X : Type*} [MulAction Circle X] (x : X) : Prop :=
  ∃ t : Circle, t ≠ 1 ∧ t • x = x

/-- `D`, with the involution `τ` and the map `f` (which picks a point in the orbit), is the double
branched cover of the orbit space of `X` over the orbits of `f a` and `f b`. -/
def IsDoubleBranchedCover {X D : Type*} [MetricSpace X] [MulAction Circle X] [MetricSpace D]
    (τ : D → D) (f : D → X) (a b : D) : Prop :=
  IsGeodesic D ∧ Isometry τ ∧ (∀ p, τ (τ p) = p) ∧ a ≠ b ∧ (∀ p, τ p = p ↔ p = a ∨ p = b) ∧
  IsConnected {p : D | p ≠ a ∧ p ≠ b} ∧
  (∀ x : X, ∃ (p : D) (t : Circle), t • f p = x) ∧
  ∀ p q : D, orbitDist (f p) (f q) = min (dist p q) (dist p (τ q))

/-- Condition Q₀ holds for every fixed-point-free, faithful, isometric circle action on a closed
orientable 3-dimensional Alexandrov space of curvature at least 1. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
      [FaithfulSMul Circle X],
      IsSphericalManifold X → dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
      (∀ t : Circle, Isometry (fun x : X => t • x)) →
      (∀ x : X, ∃ t : Circle, t • x ≠ x) →
      (∀ x y z : X, orbitDist x y + orbitDist y z + orbitDist z x ≤ Real.pi) ∧
      (∀ (D : Type) [MetricSpace D] [CompactSpace D] (τ : D → D) (f : D → X) (a b : D),
        IsDoubleBranchedCover τ f a b → HasIsotropy (f a) → HasIsotropy (f b) →
        ∀ p q r : D, dist p q + dist q r + dist r p ≤ Real.pi) ∧
      ((∃ x y z : X, HasIsotropy x ∧ HasIsotropy y ∧ HasIsotropy z ∧
          orbitDist x y ≠ 0 ∧ orbitDist y z ≠ 0 ∧ orbitDist z x ≠ 0) →
        ∀ x y : X, orbitDist x y ≤ Real.pi / 4) := by
  sorry

end OMA.S_arxiv_1805_09362_c2
