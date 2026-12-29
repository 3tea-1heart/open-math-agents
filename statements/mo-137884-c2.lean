-- corrects: mo-137884
import Mathlib

/-!
# A k-equiprojective polyhedron exists for every k at least 5

Source: https://mathoverflow.net/questions/137884/equiprojective-polyhedra
Credit: @yhay81

The source defines an equiprojective polyhedron as one whose orthogonal projections, with the
exception of projections in directions parallel to a face, are all n-gons for the same n.
Its question Q1 asks: is there a k-equiprojective polyhedron for every k at least 5?
The theorem below states the affirmative answer.

The former edition only treated the vertices of one projection of the cube.

Conventions. The polyhedron is even required to be convex: the convex hull of a finite set of
points of three-dimensional Euclidean space, with nonempty interior. A face is a two-dimensional exposed
face. The projection in direction v is the orthogonal projection onto the plane orthogonal to v,
and the number of vertices of a projection is the number of its extreme points.

The affirmative answer is in Ian Agol's answer: the product of a convex k-gon and an interval is
(k+2)-equiprojective. The addendum to the question notes that the paper of Hasan et al. cited
there already states this for prisms.

Not treated here: the follow-up part of Q1 (for which k, if not for all k at least 5), which does
not arise after an affirmative answer, and Q2 (describe or construct all equiprojective polyhedra),
which the addendum calls the real open problem.
-/

namespace OMA.S_mo_137884_c2

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedron: the convex hull of finitely many points, with nonempty interior. -/
def IsPolyhedron (P : Set E3) : Prop :=
  (∃ S : Set E3, S.Finite ∧ P = convexHull ℝ S) ∧ (interior P).Nonempty

/-- `F` is a (two-dimensional) face of `P`. -/
def IsFace (P F : Set E3) : Prop :=
  IsExposed ℝ P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- The direction `v` is parallel to some face of `P`. -/
def ParallelToFace (P : Set E3) (v : E3) : Prop :=
  ∃ F : Set E3, IsFace P F ∧ v ∈ vectorSpan ℝ F

/-- The orthogonal projection of `P` in direction `v`, a subset of the plane orthogonal to `v`. -/
noncomputable def shadow (P : Set E3) (v : E3) : Set (ℝ ∙ v)ᗮ :=
  (ℝ ∙ v)ᗮ.orthogonalProjectionOnto '' P

/-- `P` is a `k`-equiprojective polyhedron: in every direction that is not parallel to a face,
its projection is a convex polygon with exactly `k` vertices. -/
def IsEquiprojective (k : ℕ) (P : Set E3) : Prop :=
  IsPolyhedron P ∧
    ∀ v : E3, v ≠ 0 → ¬ ParallelToFace P v → (Set.extremePoints ℝ (shadow P v)).ncard = k

theorem main : ∀ k : ℕ, 5 ≤ k → ∃ P : Set E3, IsEquiprojective k P := by
  sorry

end OMA.S_mo_137884_c2
