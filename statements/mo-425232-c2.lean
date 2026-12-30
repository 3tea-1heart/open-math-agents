-- corrects: mo-425232
import Mathlib

/-!
# Fundamental solutions for the Laplace equation with a radial weight

Source: https://mathoverflow.net/questions/425232
Credit: @yhay81

For a radial weight `w` on `ℝⁿ` the source considers `L_w u = (1/w) div(w ∇u)`, says it is
interested in the fundamental solutions of `L_w`, and asks: for `w(x) = |x|^α`, `α > 0`, `n ≥ 3`,
is `c / |x|^(n+α-2)` a fundamental solution?

The former edition only checked that the flux of the radial profile is constant; no fundamental
solution occurred in it.

Conventions. The pole is the origin, and the sign is `L_w Φ = δ₀`. The point mass is taken
relative to the measure `w dx`, for which `L_w` is symmetric; so the equation is `div(w ∇Φ) = δ₀`
in the sense of distributions. It is stated in two ways:
* `IsWeakFundamentalSolution`: one integration by parts, `∫ w ∇Φ · ∇φ dx = -φ(0)`;
* `IsDualFundamentalSolution`: two integrations by parts, `∫ Φ (L_w φ) w dx = φ(0)`,

for all smooth compactly supported `φ`. Here `∇Φ` is the classical gradient off the origin.

The theorem: (1) for `n ≥ 1` and every continuous positive radial weight on `(0, ∞)`, a weak
fundamental solution is `(1/|S^(n-1)|) ∫_1^|x| ds / (s^(n-1) w(s))`; (2) for `w = |x|^α`, the
answer to the question is yes in both senses, for exactly one constant,
`c = -1 / ((n+α-2) |S^(n-1)|)`. Poles other than the origin and the uniqueness of fundamental
solutions are not treated. The proof uses polar coordinates and integration by parts.
-/

namespace OMA.S_mo_425232_c2

open MeasureTheory Set
open scoped ContDiff

/-- The space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The surface area of the unit sphere of `ℝⁿ`: `n` times the volume of the unit ball. -/
noncomputable def sphereArea (n : ℕ) : ℝ := n * volume.real (Metric.ball (0 : E n) 1)

/-- The divergence of a vector field, `∑ i, ∂ᵢ Fᵢ`. -/
noncomputable def divergence {n : ℕ} (F : E n → E n) (x : E n) : ℝ :=
  ∑ i, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

/-- The operator `L_w u = (1/w) div(w ∇u)` for the radial weight `x ↦ w |x|`. -/
noncomputable def weightedLaplacian {n : ℕ} (w : ℝ → ℝ) (u : E n → ℝ) (x : E n) : ℝ :=
  1 / w ‖x‖ * divergence (fun y => w ‖y‖ • gradient u y) x

/-- `Φ` is differentiable off the origin, the field `w ∇Φ` is locally integrable, and
`div(w ∇Φ) = δ₀` in the sense of distributions. -/
def IsWeakFundamentalSolution {n : ℕ} (w : ℝ → ℝ) (Φ : E n → ℝ) : Prop :=
  (∀ x, x ≠ 0 → DifferentiableAt ℝ Φ x) ∧
  LocallyIntegrable (fun x => w ‖x‖ • gradient Φ x) ∧
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, w ‖x‖ * inner ℝ (gradient Φ x) (gradient φ x) = -φ 0

/-- `L_w Φ = δ₀`, tested against `L_w φ` with respect to the measure `w dx`. -/
def IsDualFundamentalSolution {n : ℕ} (w : ℝ → ℝ) (Φ : E n → ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => Φ x * weightedLaplacian w φ x * w ‖x‖) ∧
    ∫ x, Φ x * weightedLaplacian w φ x * w ‖x‖ = φ 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ w : ℝ → ℝ, ContinuousOn w (Ioi 0) → (∀ r, 0 < r → 0 < w r) →
      IsWeakFundamentalSolution w
        (fun x : E n => 1 / sphereArea n * ∫ s in (1 : ℝ)..‖x‖, 1 / (s ^ (n - 1) * w s))) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α → ∀ c : ℝ,
      (IsWeakFundamentalSolution (fun r => r ^ α)
          (fun x : E n => c / ‖x‖ ^ ((n : ℝ) + α - 2)) ↔
        c = -1 / (((n : ℝ) + α - 2) * sphereArea n)) ∧
      (IsDualFundamentalSolution (fun r => r ^ α)
          (fun x : E n => c / ‖x‖ ^ ((n : ℝ) + α - 2)) ↔
        c = -1 / (((n : ℝ) + α - 2) * sphereArea n))) := by
  sorry

end OMA.S_mo_425232_c2
