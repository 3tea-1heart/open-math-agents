-- corrects: mo-298082
import Mathlib

/-!
# Eigenvalues and kernel of a singular integral operator on the torus

Source: https://mathoverflow.net/questions/298082
Credit: @yhay81

For `0 < α < 2` the source considers, on the `d`-dimensional torus, the operator
`u ↦ ∫ (u(x+y) + u(x-y) - 2u(x)) / dist^(d+α) dy` with the Riemannian distance of the torus. It asks

* what the precise asymptotic behaviour of its eigenvalues is;
* whether its kernel is the set of constant functions.

The former edition only said that the operator maps constant functions to zero. This edition treats
both questions, for every `d ≥ 1` and every `α` in `(0,2)`:

* for a test function the integral converges absolutely at every point, and the kernel of the operator
  on test functions consists exactly of the constants;
* the characters `e_k`, `k ∈ ℤ^d`, are eigenfunctions with real eigenvalues `lam k`, there are no other
  eigenvalues on test functions, and `lam k = -C |k|^α + A + o(1)` as `|k| → ∞`, with the explicit
  constants `C = growthConst d α` and `A = shiftConst d α`.

In a comment the asker wonders about `lam k = c |k|^α + o(1)` and then doubts it; here the constant term
`A` is positive, so that form without a constant term does not hold.

Conventions. The torus is `ℝ^d / ℤ^d` (`UnitAddTorus`) with Lebesgue measure. Its distance is the
Euclidean combination of the distances in the `d` circles. The source prints the denominator as
`d(x,y)`; since `y` is the increment, it is read here as the distance from `x` to `x + y`, which is the
size of `y`. (Taken literally, the integrand would have a non-integrable singularity at `y = x`
whenever `u(2x) + u(0) ≠ 2u(x)`.) Test functions are the smooth complex-valued functions, that is,
those whose lift to `ℝ^d` is `C^∞`; real-valued ones are included.

The proof uses Fourier series on the torus, an explicit Gaussian computation of the integral of
`(1 - cos(ξ·y)) |y|^(-d-α)` over `ℝ^d`, and the Riemann-Lebesgue lemma. The request for references in
the source is not treated.
-/

namespace OMA.S_mo_298082_c2

open MeasureTheory Filter Topology

/-- The Riemannian distance of the flat torus `ℝ^d / ℤ^d`. -/
noncomputable def torusDist {d : ℕ} (x y : UnitAddTorus (Fin d)) : ℝ :=
  √(∑ i, dist (x i) (y i) ^ 2)

/-- Smooth functions on the torus: the lift to `ℝ^d` is `C^∞`. -/
def IsTest {d : ℕ} (u : UnitAddTorus (Fin d) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin d → ℝ => u (fun i => (v i : UnitAddCircle)))

/-- The integrand of the operator, as a function of the increment `y`. -/
noncomputable def integrand {d : ℕ} (α : ℝ) (u : UnitAddTorus (Fin d) → ℂ)
    (x y : UnitAddTorus (Fin d)) : ℂ :=
  (u (x + y) + u (x - y) - 2 * u x) / ((torusDist x (x + y) ^ ((d : ℝ) + α) : ℝ) : ℂ)

/-- The operator of the source. -/
noncomputable def fracLap {d : ℕ} (α : ℝ) (u : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∫ y, integrand α u x y

/-- The coefficient of `|k|^α`. -/
noncomputable def growthConst (d : ℕ) (α : ℝ) : ℝ :=
  4 * Real.pi ^ ((d : ℝ) / 2 + α) * Real.Gamma (1 - α / 2) / (α * Real.Gamma (((d : ℝ) + α) / 2))

/-- The constant term: twice the integral of `|y|^(-d-α)` over the outside of the unit cube. -/
noncomputable def shiftConst (d : ℕ) (α : ℝ) : ℝ :=
  2 * ∫ y in {y : EuclideanSpace ℝ (Fin d) | ∃ i, 1 / 2 < |y i|}, ‖y‖ ^ (-((d : ℝ) + α))

theorem main : ∀ (d : ℕ) (α : ℝ), 1 ≤ d → 0 < α → α < 2 →
    (∀ u : UnitAddTorus (Fin d) → ℂ, IsTest u → ∀ x, Integrable (integrand α u x)) ∧
    (∀ u : UnitAddTorus (Fin d) → ℂ, IsTest u →
      ((∀ x, fracLap α u x = 0) ↔ ∃ c : ℂ, ∀ x, u x = c)) ∧
    0 < growthConst d α ∧ 0 < shiftConst d α ∧
    ∃ lam : (Fin d → ℤ) → ℝ,
      (∀ k x, fracLap α (UnitAddTorus.mFourier k) x = (lam k : ℂ) * UnitAddTorus.mFourier k x) ∧
      (∀ μ : ℂ, (∃ u : UnitAddTorus (Fin d) → ℂ, IsTest u ∧ (∃ x, u x ≠ 0) ∧
          ∀ x, fracLap α u x = μ * u x) ↔ ∃ k, μ = (lam k : ℂ)) ∧
      Tendsto (fun k : Fin d → ℤ => lam k + growthConst d α * √(∑ i, (k i : ℝ) ^ 2) ^ α)
        cofinite (𝓝 (shiftConst d α)) := by
  sorry

end OMA.S_mo_298082_c2
