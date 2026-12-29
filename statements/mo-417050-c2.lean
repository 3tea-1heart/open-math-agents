-- corrects: mo-417050
import Mathlib

/-!
# Reduced Voronoi cells and Delaunay triangles

Source: https://mathoverflow.net/questions/417050
Credit: @yhay81

The question is about a passage of `Differentiable Surface Triangulation` (arXiv 2109.10695).
`V` is a set of vertices in the plane, `T` its Delaunay triangulation, `t` a triangle with vertices
in `V` and circumcenter `c`. The reduced cell of a vertex of `t` is its Voronoi cell after the other
two vertices of `t` are ignored. The source asks:

* Question 1: is the reduced cell the intersection of the half-planes `H_{j<m}` over the vertices
  `m` other than the three vertices of `t`?
* Questions 2 and 3: is `t ∈ T` equivalent to `c` lying in the intersection of the three reduced
  cells? (The asker proves one direction and is stuck on the other.)
* Question 4: or is it equivalent to `c` lying in their union? (The source prints this union as
  `a_{j|i} ∪ a_{j|k} ∪ a_{j|l}`; it is read here as the union of the three reduced cells.)

The theorem answers yes to all of them; both readings are correct, because `c` lies in one reduced
cell exactly when it lies in all three. This is a claim about the point `c`, not an equality of the
union and the intersection as sets.

The former edition stated only Question 1. Here that question is the first clause, and it follows
directly from the definitions, for closed and for strict half-planes alike.

Conventions.
* `t ∈ T` means that no vertex of `V` is strictly inside the circumcircle of `t`. The second clause
  shows that this agrees with formula (3) of the source, `c ∈ a_j ∩ a_k ∩ a_l`.
* Half-planes are closed (`dist x p ≤ dist x s`). With strict inequalities formula (3) could never
  hold, since `c` is equidistant from the three vertices.
* The last clause treats strict half-planes in the reduced cells, under the assumption that no
  other vertex of `V` is on the circumcircle of `t`.
* If other vertices are on that circumcircle, then `T` contains every triangle with the
  empty-circle property, so its triangles can overlap.
* `V` may be any set, finite or not. Triangles are nondegenerate (`Affine.Triangle`).
-/

namespace OMA.S_mo_417050_c2

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed half-plane of the points at least as close to `p` as to `s`. -/
def closedHalf (p s : Plane) : Set Plane := {x | dist x p ≤ dist x s}

/-- The open half-plane of the points strictly closer to `p` than to `s`. -/
def openHalf (p s : Plane) : Set Plane := {x | dist x p < dist x s}

/-- The Voronoi cell of `p` for the set of sites `S`: the intersection of the half-planes `H p s`
over all sites `s` other than `p`. Here `H` is `closedHalf` or `openHalf`. -/
def cell (H : Plane → Plane → Set Plane) (S : Set Plane) (p : Plane) : Set Plane :=
  ⋂ s ∈ S \ {p}, H p s

/-- The reduced Voronoi cell of the vertex `i` of the triangle `t`: the Voronoi cell of that vertex
after the other two vertices of `t` are deleted from the set of sites `V`. -/
def reducedCell (H : Plane → Plane → Set Plane) (V : Set Plane) (t : Affine.Triangle ℝ Plane)
    (i : Fin 3) : Set Plane :=
  cell H (V \ {s | ∃ m : Fin 3, m ≠ i ∧ s = t.points m}) (t.points i)

/-- The Delaunay triangles of `V`: the triangles with vertices in `V` whose open circumdisk
contains no point of `V`. -/
def delaunay (V : Set Plane) : Set (Affine.Triangle ℝ Plane) :=
  {t | (∀ i, t.points i ∈ V) ∧ ∀ s ∈ V, s ∉ Metric.ball t.circumcenter t.circumradius}

theorem main : ∀ (V : Set Plane) (t : Affine.Triangle ℝ Plane), (∀ i, t.points i ∈ V) →
    -- Question 1
    (∀ H i, reducedCell H V t i =
      ⋂ s ∈ {s ∈ V | ∀ m, s ≠ t.points m}, H (t.points i) s) ∧
    -- formula (3)
    (t ∈ delaunay V ↔ t.circumcenter ∈ ⋂ i, cell closedHalf V (t.points i)) ∧
    -- Questions 2 and 3
    (t ∈ delaunay V ↔ t.circumcenter ∈ ⋂ i, reducedCell closedHalf V t i) ∧
    -- Question 4
    (t ∈ delaunay V ↔ t.circumcenter ∈ ⋃ i, reducedCell closedHalf V t i) ∧
    -- Questions 2 to 4 with strict half-planes
    ((∀ s ∈ V, dist s t.circumcenter = t.circumradius → ∃ m, s = t.points m) →
      (t ∈ delaunay V ↔ t.circumcenter ∈ ⋂ i, reducedCell openHalf V t i) ∧
      (t ∈ delaunay V ↔ t.circumcenter ∈ ⋃ i, reducedCell openHalf V t i)) := by
  sorry

end OMA.S_mo_417050_c2
