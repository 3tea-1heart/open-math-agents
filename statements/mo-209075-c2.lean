-- corrects: mo-209075
import Mathlib

/-!
# Limit of the mean of an Ornstein-Uhlenbeck process with periodic mean-reversion level

Source: https://mathoverflow.net/questions/209075
Credit: @yhay81

Question treated: let `dx_t = θ (f(t) - x_t) dt + σ dW_t` with `θ, σ > 0`, `W` a Brownian motion and
`f` periodic with period `τ`. What is the limit of `E(x_t)`?

Answer stated here: `E(x_t) - q(t)` tends to `0`, where `q` is the `τ`-periodic function
`q(t) = θ / (1 - exp(-θτ)) * ∫_0^τ exp(-θu) f(t - u) du`. The mean `E(x_t)` has a limit `L` in the
ordinary sense exactly when `f` is constantly equal to `L`.

The former edition checked one deterministic example (`θ = 1`, `f = sin`) and contained neither the
stochastic equation, nor Brownian motion, nor an expectation, nor a general periodic `f`.

Conventions:
* `W` is a Brownian motion in the sense of Mathlib (`ProbabilityTheory.IsBrownianReal`).
* As the noise is additive, the equation is written in integral form without a stochastic integral:
  almost surely, `x_t = x_0 + ∫_0^t θ (f(s) - x_s) ds + σ W_t` for all `t ≥ 0`, with continuous paths.
* The `well behaved` function `f` is assumed continuous, and `τ > 0`.
* The initial value `x_0` may be any integrable random variable; a fixed number is a special case.
  Neither adaptedness of `X` nor independence of `x_0` and `W` is assumed, so the statement covers
  the usual solutions. That `E(x_t)` exists for every `t` is part of the conclusion.

The proof solves the equation path by path by variation of constants and then takes expectations.

The broader question of the source, what is known about the process for a general `f`, is not treated.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace OMA.S_mo_209075_c2

/-- `X` is a (pathwise continuous) solution of `dX_t = θ (f(t) - X_t) dt + σ dW_t`, `t ≥ 0`,
written in integral form. -/
structure IsSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ σ : ℝ) (f : ℝ → ℝ)
    (W X : ℝ≥0 → Ω → ℝ) : Prop where
  continuous_paths : ∀ᵐ ω ∂P, Continuous fun t => X t ω
  equation : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X t ω = X 0 ω + (∫ s in (0 : ℝ)..t, θ * (f s - X s.toNNReal ω)) + σ * W t ω

/-- The periodic function `q(t) = θ / (1 - exp(-θτ)) * ∫_0^τ exp(-θu) f(t - u) du`. -/
noncomputable def periodicMean (θ τ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ / (1 - Real.exp (-θ * τ)) * ∫ u in (0 : ℝ)..τ, Real.exp (-θ * u) * f (t - u)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ σ τ : ℝ) (f : ℝ → ℝ) (W X : ℝ≥0 → Ω → ℝ),
    0 < θ → 0 < σ → 0 < τ → Continuous f → Function.Periodic f τ →
    IsBrownianReal W P → Integrable (X 0) P → IsSolution P θ σ f W X →
    (∀ t, Integrable (X t) P) ∧
    Function.Periodic (periodicMean θ τ f) τ ∧
    Tendsto (fun t : ℝ≥0 => (∫ ω, X t ω ∂P) - periodicMean θ τ f t) atTop (𝓝 0) ∧
    ∀ L : ℝ, Tendsto (fun t : ℝ≥0 => ∫ ω, X t ω ∂P) atTop (𝓝 L) ↔ ∀ t, f t = L := by
  sorry

end OMA.S_mo_209075_c2
