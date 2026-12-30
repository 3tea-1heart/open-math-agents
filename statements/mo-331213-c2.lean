-- corrects: mo-331213
import Mathlib

/-!
# How convexity gives the integral inequality with a cutoff function

Source: https://mathoverflow.net/questions/331213
Credit: @yhay81

The question asks how the convexity of `p` gives
`∫_δ^t ∫_Ω p(u) (-Δφ) ≤ ∫_δ^t ∫_Ω ∇u · ∇(φ p'(u))`,
a step in the paper on the heat equation with a singular potential that it links.
The former edition states only a pointwise inequality between five real numbers; it has no integral,
no domain, no function `p` and no Laplacian. This edition states the integral inequality itself, and also
the identity that shows where convexity enters: for every `p` of class `C²` the right side equals the
left side plus `∫_δ^t ∫_Ω φ p''(u) |∇u|²`. This is the argument of Connor Mooney's comment
under the question.

Conventions. `∇` and `Δ` act in the space variable. The question does not list hypotheses, so the ones here are chosen: `Ω` is an open subset
of `ℝ^N`, bounded or not; `p` is of class `C²` on `ℝ`; `φ` is of class `C²`, does not depend on time, and
has compact support inside `Ω`; `φ ≥ 0` is assumed for the inequality (the comment says
`positive cutoff`). The function `u` (the `u_n` of the question) is differentiable in space on `Ω`, and
`u` and its spatial gradient are continuous on `[δ, t] × Ω`. No equation for `u` is used. Under these
hypotheses all the integrands are continuous on `[δ, t] × Ω` and vanish outside `[δ, t] × supp φ`,
so all the integrals are finite.
-/

namespace OMA.S_mo_331213_c2

open MeasureTheory Set
open scoped Gradient Laplacian

theorem main : ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (δ t : ℝ)
    (p : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
    IsOpen Ω → δ ≤ t → ContDiff ℝ 2 p →
    ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ s ∈ Icc δ t, DifferentiableOn ℝ (u s) Ω) →
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) => u z.1 z.2) (Icc δ t ×ˢ Ω) →
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin N) => ∇ (u z.1) z.2) (Icc δ t ×ˢ Ω) →
    ((∫ s in δ..t, ∫ x in Ω, inner ℝ (∇ (u s) x) (∇ (fun y => φ y * deriv p (u s y)) x)) =
        (∫ s in δ..t, ∫ x in Ω, p (u s x) * (-(Δ φ x))) +
          ∫ s in δ..t, ∫ x in Ω, φ x * deriv (deriv p) (u s x) * ‖∇ (u s) x‖ ^ 2) ∧
    (ConvexOn ℝ univ p → (∀ x, 0 ≤ φ x) →
      (∫ s in δ..t, ∫ x in Ω, p (u s x) * (-(Δ φ x))) ≤
        ∫ s in δ..t, ∫ x in Ω, inner ℝ (∇ (u s) x) (∇ (fun y => φ y * deriv p (u s y)) x)) := by
  sorry

end OMA.S_mo_331213_c2
