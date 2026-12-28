-- corrects: mo-344268
import Mathlib

/-!
# The ratio |t| / (1 - r) on a triangle in the unit disk

Source: https://mathoverflow.net/questions/344268
Credit: @yhay81

The question: let `z₁ = r₁ e^{i t₁}` and `z₂ = r₂ e^{i t₂}` be points of the open unit disk with
`|t_j| ≤ π/2`, not collinear with `1`. Is
`|t| / (1 - r) ≤ max (|t₁| / (1 - r₁)) (|t₂| / (1 - r₂))`
for every `z = r e^{i t}` in the triangle with vertices `z₁`, `z₂`, `1`?
The statement below is the affirmative answer.

The former edition stated only the inequality for `|1 - z| / (1 - |z|)`, which the source gives as
known background; the inequality that is asked about was left out. That background inequality is not
restated here, and the source asks no other question.

Conventions:
* `r = ‖z‖` and `t = Complex.arg z`, the angle in `(-π, π]`; for `z = 0`, where the angle is not
  determined, Mathlib takes `arg 0 = 0`.
* The triangle is the convex hull of the three points.
* The vertex `z = 1` is excluded, since the quotient is `0 / 0` there.
-/

namespace OMA.S_mo_344268_c2

theorem main : ∀ z₁ z₂ : ℂ, ‖z₁‖ < 1 → ‖z₂‖ < 1 →
    |Complex.arg z₁| ≤ Real.pi / 2 → |Complex.arg z₂| ≤ Real.pi / 2 →
    ¬ Collinear ℝ ({z₁, z₂, 1} : Set ℂ) →
    ∀ z ∈ convexHull ℝ ({z₁, z₂, 1} : Set ℂ), z ≠ 1 →
      |Complex.arg z| / (1 - ‖z‖) ≤
        max (|Complex.arg z₁| / (1 - ‖z₁‖)) (|Complex.arg z₂| / (1 - ‖z₂‖)) := by
  sorry

end OMA.S_mo_344268_c2
