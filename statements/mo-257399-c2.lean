-- corrects: mo-257399
import Mathlib

/-!
# An almost continuous map from the `n`-dimensional ball to the unit circle

Source: https://mathoverflow.net/questions/257399
Credit: @yhay81

The question asks for a map `T` from the `n`-dimensional ball `Bⁿ` to the unit circle `S¹` that
spreads the points of `Bⁿ` evenly on `S¹` and is continuous except at as few points as possible.
Asked in the comments what evenly means, the asker explains that the image of a randomly chosen
point of `Bⁿ` should be distributed evenly on `S¹`.

The former edition stated only the numerical example given in the question for the metric `e`
(smallest angle divided by `2π`), not the question itself. This edition states the question, with
the best possible number of discontinuities, namely none: for every `n ≥ 1` there is a map `T`
which is continuous on the whole closed unit ball, and for which the image of a uniformly random
point of the ball is uniformly distributed on the circle.

Conventions.
* `Bⁿ` is the closed unit ball of `EuclideanSpace ℝ (Fin n)`. The values of `T` outside the ball
  play no role. The case `n = 0`, where the ball is a single point, is excluded.
* `S¹` is Mathlib's `Circle`, the unit circle of `ℂ`. Its topology is the one induced from `ℂ`,
  which is also the topology of the metric `e` of the question.
* Uniform distribution is expressed by arcs. The arc that starts at angle `α` and has angular
  length `θ`, with `0 ≤ θ ≤ 2π`, is the image of `[α, α + θ]` under `t ↦ exp (i t)`. The set of
  points of the ball which `T` sends into this arc has volume `θ / (2π)` times the volume of the
  ball, so a random point of the ball lands in the arc with probability `θ / (2π)`.

The construction is the one suggested in the comments to the question (in words in one comment, and
as an explicit formula in a comment by Pietro Majer): project the ball to the first coordinate, and
stretch the interval `[-1, 1]` around the circle so that slices of the ball go to arcs of length
proportional to the volume of the slice.
-/

namespace OMA.S_mo_257399_c2

open MeasureTheory Metric

/-- For every `n ≥ 1` there is a map from the closed unit ball of `ℝⁿ` to the unit circle without
any point of discontinuity which sends the uniform distribution on the ball to the uniform
distribution on the circle: each arc of angular length `θ` receives the fraction `θ / (2π)` of the
volume of the ball. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ T : EuclideanSpace ℝ (Fin n) → Circle,
      ContinuousOn T (closedBall 0 1) ∧
      ∀ α θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
            T ⁻¹' (Circle.exp '' Set.Icc α (α + θ)))
          = ENNReal.ofReal (θ / (2 * Real.pi)) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  sorry

end OMA.S_mo_257399_c2
