-- corrects: mo-133450
import Mathlib

/-!
# A Hubbard-Stratonovich transformation for exp(xy)

Source: https://mathoverflow.net/questions/133450
Credit: @yhay81

The question recalls `exp(x^2) = (4π)^(-1/2) ∫ exp(-u^2/4 - x u) du` and asks whether there is an
analogous transformation that writes `exp(x y)`, for two numbers `x, y`, as such an integral.
The former edition stated only the recalled identity for `exp(x^2)`, not the one for `exp(x y)`.

`Analogous` is read as: a Gaussian integral whose exponent is linear in `x` and in `y`.
The theorem has three parts.

1. Yes, with two real Gaussian variables `u, v` and an imaginary coefficient: for all complex
   `x, y` (in particular all real ones),
   `exp(x y) = (4π)^(-1) ∫∫ exp(-(u^2 + v^2)/4 - (x+y)/2 * u - i (x-y)/2 * v) du dv`,
   and the integrand is integrable.
2. One real Gaussian variable is not enough: there are no complex `C, a, b, c` with `Re a > 0` and
   `exp(x y) = C ∫ exp(-a u^2 + (b x + c y) u) du` for all real `x, y`.
3. Real coefficients are not enough: for no `n`, no (positive) measure `μ` on `ℝ^n`, Gaussian or
   not, and no real linear forms `L, M` is `exp(x y) = ∫ exp(x L(u) + y M(u)) dμ(u)` for all
   real `x, y`.

Part 1 follows the comments under the question: Peter Michor suggests writing `x y` through squares,
Igor Khavkine suggests a two-dimensional Gaussian integral and, for the negative square,
the identity `exp(-x^2) = (4π)^(-1/2) ∫ exp(-u^2/4 + i u x) du`. Part 3 is related to the
convergence problem that James raises there.
-/

namespace OMA.S_mo_133450_c2

open MeasureTheory

/-- The two-variable Gaussian integrand; its exponent is linear in `x` and in `y`. -/
noncomputable def kernel (x y : ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 4
    - (x + y) / 2 * p.1 - Complex.I * ((x - y) / 2) * p.2)

theorem main :
    (∀ x y : ℂ, Integrable (kernel x y) ∧
      Complex.exp (x * y) = 1 / (4 * (Real.pi : ℂ)) * ∫ p : ℝ × ℝ, kernel x y p) ∧
    (¬ ∃ C a b c : ℂ, 0 < a.re ∧ ∀ x y : ℝ,
      Complex.exp ((x : ℂ) * y) =
        C * ∫ u : ℝ, Complex.exp (-a * (u : ℂ) ^ 2 + (b * x + c * y) * u)) ∧
    (¬ ∃ (n : ℕ) (μ : Measure (Fin n → ℝ)) (b c : Fin n → ℝ), ∀ x y : ℝ,
      Real.exp (x * y) =
        ∫ u : Fin n → ℝ, Real.exp (x * ∑ i, b i * u i + y * ∑ i, c i * u i) ∂μ) := by
  sorry

end OMA.S_mo_133450_c2
