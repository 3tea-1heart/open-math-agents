-- corrects: mo-362200
import Mathlib

/-!
# The weighted Lipschitz norm of a Fréchet differentiable function on a Banach space

Source: https://mathoverflow.net/questions/362200
Credit: @yhay81

`E` is a real Banach space, `v : E → (0,∞)` is continuous with `inf v > 0`, `r ∈ (0,1]`, and `ρ(x,y)` is
the infimum of `∫₀¹ v(c(t))^r ‖c'(t)‖ dt` over the `C¹` curves `c : [0,1] → E` from `x` to `y`. For a
probability measure `μ` with `∫ ρ(·,0) dμ < ∞` and a Fréchet differentiable `f` in `Lip(ρ)`, the source
asks how to show formula (3) for the norm `|∫ f dμ| + |f|_Lip(ρ)`, in particular the pointwise limit (4),
and, in its edit, the limit (7) for `ρ(x,y) / ‖x - y‖`. All three are stated here.

Correction: formula (3) of the source has `|∫ f dμ|` in the norm on the left but `∫ f dμ` without absolute
value on the right. The former edition kept this, which makes the identity false for `f = -1`. Here the
absolute value stands on both sides, as the definition of the norm requires. The former edition also did
not state (4) and (7).

Conventions: all suprema are taken in `[0,∞]`, so none of them has a default value. `f ∈ Lip(ρ)` means
that the seminorm is finite. Curves are `C¹` on `[0,1]`, with one-sided derivatives at the end points.
Formula (7) is stated for `E ≠ 0`, because for `E = 0` its supremum is over the empty set.

The bound of the seminorm by the supremum of the derivative follows the answer by Jochen Wengenroth, and
the upper bound for `ρ` near `x` by line segments is in the question.
-/

namespace OMA.S_mo_362200_c2

open MeasureTheory Set Filter Topology ENNReal

/-- The distance `ρ(x,y)`: the infimum of the weighted lengths of the `C¹` curves from `x` to `y`. -/
noncomputable def rho {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (r : ℝ) (x y : E) : ℝ :=
  sInf {l : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    l = ∫ t in (0 : ℝ)..1, v (c t) ^ r * ‖derivWithin c (Icc 0 1) t‖}

/-- The Lipschitz seminorm of `f` with respect to `d`, as an element of `[0,∞]`. -/
noncomputable def lipSeminorm {E : Type*} (d : E → E → ℝ) (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (y : E) (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / d x y)

/-- The norm `|∫ f dμ| + |f|_Lip(d)`, as an element of `[0,∞]`. -/
noncomputable def lipNorm {E : Type*} [MeasurableSpace E] (μ : Measure E) (d : E → E → ℝ)
    (f : E → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |∫ x, f x ∂μ| + lipSeminorm d f

/-- Formulas (3), (4) and (7) of the source, in this order. -/
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (v : E → ℝ) (r : ℝ) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ),
    Continuous v → (∀ x, 0 < v x) → 0 < ⨅ x, v x → 0 < r → r ≤ 1 →
    ∫⁻ x, ENNReal.ofReal (rho v r x 0) ∂μ < ∞ →
    lipSeminorm (rho v r) f < ∞ → Differentiable ℝ f →
    lipNorm μ (rho v r) f =
        (⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)) + ENNReal.ofReal |∫ x, f x ∂μ| ∧
    (∀ x : E, Tendsto
      (fun ε : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε),
        ENNReal.ofReal (|f x - f y| / rho v r x y))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)))) ∧
    (Nontrivial E → ∀ x : E, Tendsto
      (fun δ : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < δ),
        ENNReal.ofReal (rho v r x y / ‖x - y‖))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (v x ^ r)))) := by
  sorry

end OMA.S_mo_362200_c2
