-- corrects: mo-449522
import Mathlib

/-!
# Finitely many circular or straight mirrors cannot trap the light of a point source

Source: https://mathoverflow.net/questions/449522
Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question: can finitely many mirrors in the plane, each a circle or a segment, trap all the light
of a point source? `main` states that they cannot: some ray always escapes to infinity.

What changed: the original statement allowed segments only, which is the question of
https://mathoverflow.net/questions/286155. Here each mirror is a circle or a segment, as in the
question, which insists on circular mirrors.

## Conventions

* Restrictions, as suggested in the question: the mirrors are pairwise disjoint, and no mirror
  contains or encloses the source. So the source lies outside every circle and on no segment.
* Both sides of a mirror reflect. A segment reflects at its interior points only, and its endpoints
  let the light pass. A ray tangent to a circle keeps its direction.
* A ray escapes if, after finitely many reflections, it follows a half-line that meets no mirror.
  The mirrors are bounded, so a ray that leaves every bounded region does this.
-/

namespace OMA.S_mo_449522_c2

open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A mirror: the circle with center `c` and radius `r`, or the segment from `a` to `b`. -/
inductive Mirror where
  | circ (c : Plane) (r : ℝ) : Mirror
  | seg (a b : Plane) : Mirror

/-- The radius is positive, or the endpoints are distinct. -/
def Mirror.Nondegenerate : Mirror → Prop
  | .circ _ r => 0 < r
  | .seg a b => a ≠ b

/-- The mirror as a closed set, used for the condition that the mirrors are disjoint. -/
def Mirror.closedSet : Mirror → Set Plane
  | .circ c r => Metric.sphere c r
  | .seg a b => segment ℝ a b

/-- The points that reflect light: the whole circle, or the segment without its endpoints. -/
def Mirror.reflectingSet : Mirror → Set Plane
  | .circ c r => Metric.sphere c r
  | .seg a b => openSegment ℝ a b

/-- The mirror neither contains nor encloses the point `p`. -/
def Mirror.LeavesOut : Mirror → Plane → Prop
  | .circ c r, p => r < dist p c
  | .seg a b, p => p ∉ segment ℝ a b

/-- The direction after reflection at the point `x` of a ray with direction `v`. For a circle, the
component of `v` along the radius changes sign. For a segment, the component of `v` along the
segment is kept and the other one changes sign. -/
noncomputable def Mirror.reflect : Mirror → Plane → Plane → Plane
  | .circ c _, x, v => v - ((2 * ⟪v, x - c⟫_ℝ) / ‖x - c‖ ^ 2) • (x - c)
  | .seg a b, _, v => ((2 * ⟪v, b - a⟫_ℝ) / ‖b - a‖ ^ 2) • (b - a) - v

/-- A finite sequence of specular reflections followed by an unobstructed ray. -/
def Escapes {m : ℕ} (M : Fin m → Mirror) (p : Plane) : Prop :=
  ∃ (n : ℕ) (x v : Fin (n + 1) → Plane) (flight : Fin n → ℝ) (mirror : Fin n → Fin m),
    x 0 = p ∧ ‖v 0‖ = 1 ∧
    (∀ j : Fin n,
      0 < flight j ∧ x j.succ = x j.castSucc + flight j • v j.castSucc ∧
      (∀ t : ℝ, 0 < t → t < flight j → ∀ i,
        x j.castSucc + t • v j.castSucc ∉ (M i).reflectingSet) ∧
      x j.succ ∈ (M (mirror j)).reflectingSet ∧
      v j.succ = (M (mirror j)).reflect (x j.succ) (v j.castSucc)) ∧
    ∀ t : ℝ, 0 < t → ∀ i,
      x (Fin.last n) + t • v (Fin.last n) ∉ (M i).reflectingSet

/-- For every admissible finite family of mirrors, some ray from the source escapes. -/
theorem main : ∀ (m : ℕ) (M : Fin m → Mirror),
    (∀ i, (M i).Nondegenerate) →
    (∀ i j, i ≠ j → Disjoint (M i).closedSet (M j).closedSet) →
    ∀ p : Plane, (∀ i, (M i).LeavesOut p) → Escapes M p := by
  sorry

end OMA.S_mo_449522_c2
