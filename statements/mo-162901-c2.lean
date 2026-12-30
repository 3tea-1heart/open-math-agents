-- corrects: mo-162901
import Mathlib

/-!
# The metrics on `ℝ³` related to the `ℓ∞` metric are its positive multiples

Source: https://mathoverflow.net/questions/162901
Credit: @yhay81

Two metrics `d` and `d₀` on a set `X` are called related if there are constants `0 < α ≤ β` with
`α (d₀(x,y) + d₀(y,z) - d₀(x,z)) ≤ d(x,y) + d(y,z) - d(x,z) ≤ β (d₀(x,y) + d₀(y,z) - d₀(x,z))`
for all `x, y, z` in `X`. The question: is there a simple way to describe all metrics on `ℝ³` that
are related to the `ℓ∞` metric `d_∞(x,y) = max {|x_i - y_i| : 1 ≤ i ≤ 3}`?

The former edition stated only the remark, made in the text of the question, that related metrics
are bi-Lipschitz and have the same geodesics. The question itself was not stated.

This edition states the description: a metric `d` on `ℝ³` is related to `d_∞` if and only if
`d = c d_∞` for some constant `c > 0`.

Conventions. A metric is a real-valued function of two points satisfying the usual axioms. No
continuity, translation invariance or other regularity of `d` is assumed. The coordinates of a
point of `ℝ³` are numbered `0, 1, 2`.

Idea of the proof. If `y - x` and `z - y` lie in the same cone over a face of the cube, then the
defect of `d_∞` at `x, y, z` is zero, hence so is that of `d`. So on each of these cones `d` is a
difference of values of a potential. Comparing the potentials on the common face of two cones shows
that each depends on one coordinate only, and then that all of them are affine with the same slope.
-/

namespace OMA.S_mo_162901_c2

/-- `d` is a metric on `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- The defect of the triangle inequality for `x, y, z`. -/
def defect {X : Type} (d : X → X → ℝ) (x y z : X) : ℝ :=
  d x y + d y z - d x z

/-- `d` and `d₀` are related: each defect of `d` lies between fixed positive multiples of the
corresponding defect of `d₀`. -/
def Related {X : Type} (d d₀ : X → X → ℝ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ x y z,
    α * defect d₀ x y z ≤ defect d x y z ∧ defect d x y z ≤ β * defect d₀ x y z

/-- The `ℓ∞` metric on `ℝ³`. -/
def dInf (x y : Fin 3 → ℝ) : ℝ :=
  max |x 0 - y 0| (max |x 1 - y 1| |x 2 - y 2|)

/-- The metrics on `ℝ³` related to the `ℓ∞` metric are exactly its positive multiples. -/
theorem main :
    ∀ d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ, IsMetric d →
      (Related d dInf ↔ ∃ c : ℝ, 0 < c ∧ ∀ x y, d x y = c * dInf x y) := by
  sorry

end OMA.S_mo_162901_c2
