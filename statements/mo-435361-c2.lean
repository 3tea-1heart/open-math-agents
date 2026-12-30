-- corrects: mo-435361
import Mathlib

/-!
# On moments of inertia of planar and 3D convex bodies

Source: https://mathoverflow.net/questions/435361
Credit: @yhay81

Through any point of a planar figure there is a pair of perpendicular lines about which the figure has
equal moments of inertia. The question has two bullets.
(1) For a planar convex figure `C`, what can one say about the points of `C` with more than one such
pair? Is there exactly one such point? Or, if `C` is centrally symmetric, can such a point only be the
centre of symmetry?
(2) Are there variants in 3D? For example, does every convex 3D body `C` contain a point `P` with three
mutually perpendicular lines through `P` about which `C` has equal moments of inertia?

The former edition stated only the opening observation, which the source calls readily proved, and
neither of the two bullets.

This edition states an answer to both.
* In the plane, the points with more than one pair are exactly `c + q` and `c - q` for some vector `q`
  depending on `C`, where `c` is the centroid. So there are one or two of them in the plane, and they
  need not lie in `C`.
* Both suggestions in (1) fail: some centrally symmetric convex body contains exactly two such points,
  its centre not being one of them, and some centrally symmetric convex body contains none.
* In 3D, three such lines exist through every point `P` of every convex body. A comment under the
  question says that the positive answer to (2) follows from an answer to
  https://mathoverflow.net/questions/435868

Conventions: a convex body is a compact convex set with nonempty interior, with uniform density
(Lebesgue measure). In the plane, the line through `p` with direction `(cos θ, sin θ)` has distance
`|(x₂ - p₂) cos θ - (x₁ - p₁) sin θ|` from `x`. Every pair of perpendicular lines through `p` has the
direction angles `θ` and `θ + π / 2` for exactly one `θ` in `[0, π / 2)`, so different `θ` in this
interval are different pairs.
-/

namespace OMA.S_mo_435361_c2

open Real

/-- A convex body: a compact convex set with nonempty interior. -/
def IsBody {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (C : Set E) : Prop :=
  Convex ℝ C ∧ IsCompact C ∧ (interior C).Nonempty

/-- Moment of inertia of the planar figure `C` about the line through `p` with direction angle `θ`. -/
noncomputable def inertia (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
  ∫ x in C, ((x.2 - p.2) * cos θ - (x.1 - p.1) * sin θ) ^ 2

/-- More than one pair of perpendicular lines through `p` has equal moments of inertia. -/
def ManyPairs (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∃ θ₁ ∈ Set.Ico 0 (π / 2), ∃ θ₂ ∈ Set.Ico 0 (π / 2), θ₁ ≠ θ₂ ∧
    inertia C p θ₁ = inertia C p (θ₁ + π / 2) ∧ inertia C p θ₂ = inertia C p (θ₂ + π / 2)

/-- Moment of inertia of the 3D figure `C` about the line through `P` with direction `e`:
the integral over `C` of the squared distance to that line. -/
noncomputable def lineInertia (C : Set (EuclideanSpace ℝ (Fin 3)))
    (P e : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x in C, (Metric.infDist x {y | ∃ t : ℝ, y = P + t • e}) ^ 2

theorem main :
    (∀ C : Set (ℝ × ℝ), IsBody C → ∃ q : ℝ × ℝ, ∀ p : ℝ × ℝ,
        ManyPairs C p ↔ p = (⨍ x in C, x) + q ∨ p = (⨍ x in C, x) - q) ∧
    (∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ¬ ManyPairs C 0 ∧
        {p ∈ C | ManyPairs C p}.ncard = 2) ∧
    (∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ∀ p ∈ C, ¬ ManyPairs C p) ∧
    (∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsBody C → ∀ P ∈ C,
        ∃ e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
          ∀ i j, lineInertia C P (e i) = lineInertia C P (e j)) := by
  sorry

end OMA.S_mo_435361_c2
