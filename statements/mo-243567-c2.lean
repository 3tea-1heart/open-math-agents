-- corrects: mo-243567
import Mathlib

/-!
# A trace criterion for a Gaussian measure on ℝ^∞ to be concentrated on ℓ²

Source: https://mathoverflow.net/questions/243567
Credit: @yhay81

Question. Let `μ` be a centered Gaussian measure on `ℓ²` and let `Q : ℓ² → ℝ^∞` be linear and continuous.
How can one check that the image measure `Q_*(μ)` is concentrated on `ℓ² ⊆ ℝ^∞`, that is `Q_*(μ)[ℓ²] = 1`?

The asker's idea is to check that the new covariance `Q Σ Q*` (`Σ` the covariance of `μ`), a quadratic form on the
dual of `ℝ^∞`, is of trace class in some sense, and he notes that this has no rigorous meaning on `ℝ^∞` as it stands.
Here the trace is the sum of the diagonal entries of this form at the coordinate functionals `y ↦ y k`.
The theorem says that for all `μ` and `Q` this check is correct: `Q_*(μ)[ℓ²] = 1` if and only if the trace is finite.

Former edition: it stated that `Q_*(μ)[ℓ²] = 1` is equivalent to the same event being rewritten with bounded partial
sums, and it had no condition on the covariance.

Conventions. `ℝ^∞` is `ℕ → ℝ` with the topology of coordinatewise convergence (the metric in the question is read with
summable weights). Centered means that every continuous linear functional has mean zero. Degenerate Gaussian measures
are allowed.

Not treated: the minor question, on the uniqueness of the reconstruction of the space and the measure from the
Cameron-Martin space, and the asker's proposed route through measurable norms.
-/

namespace OMA.S_mo_243567_c2

open MeasureTheory ProbabilityTheory

/-- The Hilbert space `ℓ²` of square-summable real sequences. -/
abbrev H : Type := ↥(lp (fun _ : ℕ => ℝ) 2)

/-- The covariance form `Q Σ Q*` of the image measure, on the dual of `ℝ^∞`
(for a centered `μ` with covariance `Σ`): `(f, g) ↦ ∫ f(Q x) g(Q x) dμ(x)`. -/
noncomputable def imageCov [MeasurableSpace H] (μ : Measure H) (Q : H →L[ℝ] (ℕ → ℝ))
    (f g : (ℕ → ℝ) →L[ℝ] ℝ) : ℝ :=
  ∫ x, f (Q x) * g (Q x) ∂μ

/-- The `k`-th coordinate functional on `ℝ^∞`. -/
def coord (k : ℕ) : (ℕ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k

theorem main : ∀ [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsGaussian μ],
    (∀ L : H →L[ℝ] ℝ, ∫ x, L x ∂μ = 0) →
    ∀ Q : H →L[ℝ] (ℕ → ℝ),
      (μ.map Q) {y : ℕ → ℝ | Memℓp y 2} = 1 ↔
        Summable (fun k : ℕ => imageCov μ Q (coord k) (coord k)) := by
  sorry

end OMA.S_mo_243567_c2
