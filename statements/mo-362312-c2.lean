-- corrects: mo-362312
import Mathlib

/-!
# The derivative of a function that is 1-Lipschitz for a weighted path metric

Source: https://mathoverflow.net/questions/362312
Credit: @yhay81

`E` is a real Banach space, `v : E → [1, ∞)` is continuous and satisfies (1), (2), (3) of the source,
`ρ x y` is the infimum of `∫ v (c t) ‖c' t‖ dt` over the `C¹` paths `c : [0, 1] → E` from `x` to `y`,
and `d = min 1 (ρ / δ) + β ρ` with `δ > 0`, `β ≥ 0`. The source wants to show (6): a Fréchet
differentiable `f : E → ℝ` with `f 0 = 0` and Lipschitz constant at most `1` satisfies
`‖Df(x)‖ ≤ (1 / δ + β) v(x)` for every `x`.

Which metric: display (5) prints the Lipschitz constant with respect to `ρ`, but (8), which the source
infers from (5), reads `|Df(x)(x - y)| ≤ d(x, y) + ε ‖x - y‖`, with `d` and not `ρ`. DCM's answer also assumes `Lip_d(f) ≤ 1`. With
`ρ` in (5) the numbers `δ` and `β` do not enter the assumptions, and Pietro Majer comments that (6)
then cannot hold for all of them. The former edition assumed the bound with `ρ`; this edition
assumes it with `d`.

Conventions: `v₁` and `v₂` are functions on `ℝ` of which only the values on `[0, ∞)` are used. A path
is a function on `ℝ` that is `C¹` on `[0, 1]`, with the one-sided derivatives at the end points.
Lipschitz constant at most `1` is written `|f x - f y| ≤ d x y` for all `x`, `y`. The norm of `Df(x)`
is the operator norm.

The proof follows the estimate in DCM's answer, with the straight-line bound (9) of the source.
-/

namespace OMA.S_mo_362312_c2

open Set Filter

/-- The weighted length `∫₀¹ v (c t) ‖c' t‖ dt` of a path `c` on `[0, 1]`. -/
noncomputable def weightedLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (c : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..1, v (c t) * ‖derivWithin c (Icc 0 1) t‖

/-- `ρ x y`: the infimum of the weighted lengths of the `C¹` paths from `x` to `y`. -/
noncomputable def rho {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (x y : E) : ℝ :=
  sInf {L : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    L = weightedLength v c}

/-- The metric `d = min 1 (ρ / δ) + β ρ` of display (4). -/
noncomputable def dist4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (δ β : ℝ) (x y : E) : ℝ :=
  min 1 (rho v x y / δ) + β * rho v x y

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → ℝ) (v₁ v₂ : ℝ → ℝ) (c₁ θ δ β : ℝ) (f : E → ℝ),
    Continuous v → (∀ x, 1 ≤ v x) →
    ContinuousOn v₁ (Ici 0) → MonotoneOn v₁ (Ici 0) → (∀ r ≥ 0, 1 ≤ v₁ r) →
    ContinuousOn v₂ (Ici 0) → MonotoneOn v₂ (Ici 0) → (∀ r ≥ 0, 1 ≤ v₂ r) →
    (∀ x, v₁ ‖x‖ ≤ v x ∧ v x ≤ v₂ ‖x‖) →
    Tendsto v₁ atTop atTop →
    0 ≤ c₁ → 1 ≤ θ → (∀ a > 0, a * v₂ a ≤ c₁ * v₁ a ^ θ) →
    0 < δ → 0 ≤ β →
    Differentiable ℝ f → f 0 = 0 →
    (∀ x y, |f x - f y| ≤ dist4 v δ β x y) →
    ∀ x, ‖fderiv ℝ f x‖ ≤ (1 / δ + β) * v x := by
  sorry

end OMA.S_mo_362312_c2
