-- corrects: mo-197878
import Mathlib

/-!
# How far can a ball of radius r be pushed into the corner of a convex polytope?

Source: https://mathoverflow.net/questions/197878
Credit: @yhay81

For a convex polytope K in ℝ^d let K_r be the set of points x of K with B(x,r) ⊆ K. The source asks
for the value of sup_{x ∈ K} inf_{y ∈ K_r} ‖x - y‖ and, alternatively, for a simple upper bound that
goes to 0 as r → 0. The former edition treats only the interval [0,L] in dimension one.

Conventions. K is given as a bounded intersection of finitely many half-spaces ⟪a i, x⟫ ≤ b i with unit
outer normals a i (redundant ones are allowed), d ≥ 1, and K has an interior point; a polytope without
interior points has empty K_r for all r > 0. Values of r with K_r empty are excluded, because the
infimum is then over the empty set. The vertices of K are its extreme points.

The statement has three parts.
1. The exact value for every r ≥ 0 with K_r nonempty: the supremum, over the vertices v and the convex
   weights w with ∑ w i • a i ≠ 0, of (r - ∑ w i * (b i - ⟪a i, v⟫)) / ‖∑ w i • a i‖. Here
   b i - ⟪a i, v⟫ is the distance from v to the i-th bounding hyperplane.
2. For all sufficiently small r the value is C * r, where C is the largest, over the vertices v, of
   1 / dist(0, convex hull of the normals a i of the bounding hyperplanes through v). This measures
   how pointy the corners are.
3. The simple upper bound: if K contains a ball of radius R > 0, then for 0 ≤ r ≤ R the value is at
   most (diam K / R) * r.

In a comment under the question Pietro Majer notes that the maximum is attained at a vertex and that,
by similarity, the answer has the form C * r with C depending only on the vertex, as soon as K_r is
nonempty. Part 2 asserts this form for small r only; part 1 covers all r with K_r nonempty.
-/

namespace OMA.S_mo_197878_c2

open scoped RealInnerProductSpace

/-- The intersection of the half-spaces `⟪a i, x⟫ ≤ b i`. -/
def polytope {d m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, ⟪a i, x⟫ ≤ b i}

/-- The set `K_r` of the points `x` of `K` with `B(x,r) ⊆ K`. -/
def centers {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ K ∧ Metric.closedBall x r ⊆ K}

/-- The quantity `sup_{x ∈ K} inf_{y ∈ K_r} ‖x - y‖` of the source
(a finite supremum, since `K` is bounded). -/
noncomputable def farthest {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  sSup ((fun x => Metric.infDist x (centers K r)) '' K)

theorem main : ∀ (d m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ),
    0 < d → (∀ i, ‖a i‖ = 1) → Bornology.IsBounded (polytope a b) →
    (interior (polytope a b)).Nonempty →
    (∀ r : ℝ, 0 ≤ r → (centers (polytope a b) r).Nonempty →
      IsLUB {t : ℝ | ∃ v ∈ Set.extremePoints ℝ (polytope a b), ∃ w : Fin m → ℝ,
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • a i ≠ 0 ∧
          t = (r - ∑ i, w i * (b i - ⟪a i, v⟫)) / ‖∑ i, w i • a i‖}
        (farthest (polytope a b) r)) ∧
    (∃ C : ℝ,
      IsGreatest ((fun v => 1 / Metric.infDist 0 (convexHull ℝ (a '' {i | ⟪a i, v⟫ = b i}))) ''
        Set.extremePoints ℝ (polytope a b)) C ∧
      ∃ r₀ > 0, ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
        (centers (polytope a b) r).Nonempty ∧ farthest (polytope a b) r = C * r) ∧
    (∀ (c : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      Metric.closedBall c R ⊆ polytope a b → ∀ r : ℝ, 0 ≤ r → r ≤ R →
        (centers (polytope a b) r).Nonempty ∧
        farthest (polytope a b) r ≤ Metric.diam (polytope a b) / R * r) := by
  sorry

end OMA.S_mo_197878_c2
