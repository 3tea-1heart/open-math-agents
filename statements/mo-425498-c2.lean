-- corrects: mo-425498
import Mathlib

/-!
# Shortest segment sets with the shadows of a convex polygon: connected? the medial axis?

Source: https://mathoverflow.net/questions/425498
Credit: @yhay81

For a convex polygon `P` the source considers the shortest collection `S` of line segments inside `P`
such that `P` and `S` have the same orthogonal shadow in every direction. It asks what `S` is (Q1),
whether `S` is always connected (Q2) and whether `S` is the medial axis of `P` (Q3).

This edition states the negative answer to Q2 and Q3. There is a convex polygon `P` and a collection
`T` with the shadows of `P` such that no collection with the shadows of `P` that is at most as long
as `T` is connected, and none of them has the medial axis of `P` as its union. So a shortest
collection for this `P`, if there is one, is neither connected nor the medial axis; the theorem does
not claim that one exists. Q1 is not treated; the source records it as an open problem. The case of
three dimensions, which the source mentions as its further interest, is not treated either.

The former edition stated only that the two diagonals of a unit square have all its shadows and that
`2 * sqrt 2 < 4`, which is the introductory example of the source and none of its three questions.

Conventions: a collection is a finite set of nondegenerate segments, given by their endpoints, and its
length is the sum of their lengths. The shadow in direction `u` is the image under `x ↦ ⟪u, x⟫`. The
medial axis is the closure of the set of points of `P` with more than one closest point on the
boundary; the closure adds the vertices of `P`.

The source itself records the answers `not necessarily connected` and `no`, credited to Gerry
Myerson, whose comment refers to the opaque square. The proof takes `P` to be the unit square. Its `T`
joins three corners to the point `(1/4, 1/4)` and the fourth corner to the centre; its length is the
value at `x = 1/4` of the expression minimized in the link in the comment of user44143.
-/

namespace OMA.S_mo_425498_c2

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A convex polygon: the convex hull of finitely many points, with nonempty interior. -/
def IsConvexPolygon (P : Set Plane) : Prop :=
  (∃ V : Finset Plane, P = convexHull ℝ (V : Set Plane)) ∧ (interior P).Nonempty

/-- The union of a finite collection of segments, each given by its two endpoints. -/
def union (S : Finset (Plane × Plane)) : Set Plane :=
  ⋃ s ∈ S, segment ℝ s.1 s.2

/-- The total length of a finite collection of segments. -/
noncomputable def length (S : Finset (Plane × Plane)) : ℝ :=
  ∑ s ∈ S, dist s.1 s.2

/-- The orthogonal shadow of `A` on the line spanned by `u`, as a set of real numbers. -/
def shadow (u : Plane) (A : Set Plane) : Set ℝ :=
  (fun x : Plane => inner ℝ u x) '' A

/-- `S` consists of nondegenerate segments inside `P` and has the same shadows as `P`. -/
def HasShadowsOf (S : Finset (Plane × Plane)) (P : Set Plane) : Prop :=
  (∀ s ∈ S, s.1 ≠ s.2) ∧ union S ⊆ P ∧ ∀ u : Plane, shadow u (union S) = shadow u P

/-- The medial axis of `P`: the closure of the set of points of `P` that have more than one closest
point on the boundary of `P`. -/
def medialAxis (P : Set Plane) : Set Plane :=
  closure {x | x ∈ P ∧ ∃ y ∈ frontier P, ∃ z ∈ frontier P, y ≠ z ∧
    dist x y = Metric.infDist x (frontier P) ∧ dist x z = Metric.infDist x (frontier P)}

theorem main :
    ∃ P : Set Plane, IsConvexPolygon P ∧
      ∃ T : Finset (Plane × Plane), HasShadowsOf T P ∧
        ∀ S : Finset (Plane × Plane), HasShadowsOf S P → length S ≤ length T →
          ¬ IsConnected (union S) ∧ union S ≠ medialAxis P := by
  sorry

end OMA.S_mo_425498_c2
