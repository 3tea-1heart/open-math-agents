-- corrects: mo-409105
import Mathlib

/-!
# Which convex subsets of a normed space are intersections of balls?

Source: https://mathoverflow.net/questions/409105
Credit: @yhay81

For a subset `A` of a real normed space `V`, the question defines `O(A)` as the intersection of all
closed balls containing `A`, and asks for a characterization of the sets in the range of `O`. The
asker suspects that in the plane, for every norm, the range contains all line segments parallel to
one of at least two noncollinear directions. A comment on the page expresses special interest in
what happens when little or nothing is assumed about the norm. The answers aim at spaces whose unit
sphere has a unique supporting hyperplane at every point, and at Hilbert spaces: there every closed
bounded convex set should be in the range.

What was wrong with the former edition: it stated only one example from a comment (the plane with
the max norm and one set `A`), and no characterization.

Stated here, as one theorem with three parts. The characterization is complete for
finite-dimensional spaces; for infinite-dimensional spaces only the smooth case of part 3 is
treated.

1. The range of `O` for an arbitrary norm on a finite-dimensional space. A set `C` is in the range
   if and only if it is the whole space, or it is bounded and is an intersection of closed
   half-spaces `{y | φ y ≤ c}` whose normals `φ` are extreme points of the unit ball of the dual
   space. For a polygonal norm in the plane these are the half-planes with boundary parallel to an
   edge of the unit ball; if the norm is differentiable away from `0`, then every `φ` of norm one
   is an extreme point (in positive dimension).
2. The asker's conjecture: for every norm on a two-dimensional space there are two linearly
   independent directions `u`, `v` such that all segments parallel to `u` or to `v` are in the
   range.
3. A version of the case of the answers, in any dimension: if the norm is Frechet differentiable at
   every nonzero point (in infinite dimension this is a stronger assumption than the unique
   supporting hyperplanes of the answer; in finite dimension the two agree) and every continuous
   linear functional attains its norm on the closed unit ball (true in reflexive spaces), then the
   range consists of the whole space and of all closed bounded convex sets. Hilbert spaces satisfy
   both hypotheses.

Not covered: infinite-dimensional spaces that do not satisfy the two hypotheses of part 3, in
particular reflexive spaces whose unit sphere has unique supporting hyperplanes but whose norm is
not Frechet differentiable at every nonzero point.

Conventions. The balls are `Metric.closedBall x r` with any center `x` and any real `r`. For a
nonempty bounded `A` this gives the intersection over `x` of the balls with center `x` and radius
`r_A(x) = sup {‖a - x‖ : a ∈ A}` of the question, because `r_A(x)` is the least radius that works.
If `A` is unbounded, no ball contains it and `O A` is the whole space, as in the question. The
empty set is in the range, since `O ∅ = ∅`.

Argument. Part 3 and the half-space step follow the idea of the two answers on the page: balls with
centers going to infinity look like half-spaces. Parts 1 and 2 are our own write-up, using that
the norm is differentiable on a dense set, and that the derivatives of the norm are dense in the
extreme points of the dual unit ball. The subject is related to the work of Mazur and Phelps on
intersections of balls.
-/

namespace OMA.S_mo_409105_c2

/-- `O A` is the intersection of all closed balls containing `A`. -/
def O {V : Type} [NormedAddCommGroup V] (A : Set V) : Set V :=
  ⋂ (x : V) (r : ℝ) (_ : A ⊆ Metric.closedBall x r), Metric.closedBall x r

/-- The extreme points of the closed unit ball of the dual space. -/
def extremeFunctionals (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Set (StrongDual ℝ V) :=
  Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ V) 1)

/-- The range of `O`: for all finite-dimensional normed spaces (part 1), the conjecture on segments
in normed planes (part 2), and, in any dimension, for norms that are Frechet differentiable away
from `0` when all continuous linear functionals attain their norm (part 3). -/
theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : Set V),
      C ∈ Set.range (O (V := V)) ↔
        C = Set.univ ∨ (Bornology.IsBounded C ∧
          ∃ H : Set (StrongDual ℝ V × ℝ), (∀ h ∈ H, h.1 ∈ extremeFunctionals V) ∧
            C = ⋂ h ∈ H, {y : V | h.1 y ≤ h.2})) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V], Module.finrank ℝ V = 2 →
      ∃ u v : V, LinearIndependent ℝ ![u, v] ∧ ∀ (a : V) (t : ℝ),
        segment ℝ a (a + t • u) ∈ Set.range (O (V := V)) ∧
        segment ℝ a (a + t • v) ∈ Set.range (O (V := V))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (∀ φ : StrongDual ℝ V, ∃ e : V, ‖e‖ ≤ 1 ∧ φ e = ‖φ‖) →
      (∀ x : V, x ≠ 0 → DifferentiableAt ℝ (fun y : V => ‖y‖) x) →
      ∀ C : Set V, C ∈ Set.range (O (V := V)) ↔
        C = Set.univ ∨ (IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C)) := by
  sorry

end OMA.S_mo_409105_c2
