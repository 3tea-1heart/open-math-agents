-- corrects: mo-309455
import Mathlib

/-!
# Infinite logarithmic energy for a non-atomic doubling measure

Source: https://mathoverflow.net/questions/309455
Credit: @yhay81

For a metric measure space `(X, μ, d)` with `μ` doubling and a relatively compact set `U` in `X`, the
source puts `I(U, μ, d) = ∫_U ∫_U log^2 (d(x,y)) dμ(x) dμ(y)` and asks whether there are examples for
which `I` is not finite. After Christian Remling's comment that a one-point space gives such examples,
the asker (BigM) rules that out and asks for counterexamples with non-atomic measures and non-discrete
spaces.

The former edition does not contain this restriction, so atomic measures on discrete spaces satisfy
it. Here `μ` has no atoms and `X` has no isolated point (this is stronger than `X` not being discrete).

Conventions: `μ` is a Borel measure; doubling means that open balls of positive radius have positive
finite measure and that `μ (ball x (2 r)) ≤ C * μ (ball x r)` with one finite constant `C`; `U` is
relatively compact when its closure is compact; `I` is a lower Lebesgue integral of a non-negative
function, and not finite means that it equals `⊤`. Mathlib has `Real.log 0 = 0`, so the diagonal
contributes nothing to the formal integral; it is a null set here because `μ` has no atoms.

Example used in the proof: binary sequences with the fair coin product measure and
`d(x,y) = exp(-2^n)`, where `n` is the first index at which `x` and `y` differ, and `U = X`.
-/

namespace OMA.S_mo_309455_c2

open MeasureTheory

/-- `μ` is a doubling measure: balls have positive finite measure, and doubling the radius multiplies
the measure by at most a constant. -/
def IsDoubling {X : Type} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ (x : X) (r : ℝ), 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
  ∃ C : NNReal, ∀ (x : X) (r : ℝ), 0 < r →
    μ (Metric.ball x (2 * r)) ≤ C * μ (Metric.ball x r)

/-- The double integral `I(U, μ, d)` of `log^2 (d(x,y))` over `U × U`. -/
noncomputable def energy {X : Type} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (U : Set X) : ENNReal :=
  ∫⁻ y in U, ∫⁻ x in U, ENNReal.ofReal (Real.log (dist x y) ^ 2) ∂μ ∂μ

theorem main : ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (μ : Measure X),
    IsDoubling μ ∧ NoAtoms μ ∧ (∀ x : X, (nhdsWithin x {x}ᶜ).NeBot) ∧
    ∃ U : Set X, IsCompact (closure U) ∧ energy μ U = ⊤ := by
  sorry

end OMA.S_mo_309455_c2
