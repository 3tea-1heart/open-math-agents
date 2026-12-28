import Mathlib

/-!
# Analytic Tetration and Natural Rates of Growth

Source: https://mathoverflow.net/questions/281619
Credit: @Polymath45

The final paragraph proposes a precise test for option (c). Can fractional
exponentials to bases e and 2 at different positive orders agree for
arbitrarily large inputs? We state that test with the author's standard
analytic tetrations and the inverse-height identity on nonnegative heights.

The same author spells out the base convention and asks the related
zero-limit question in https://mathoverflow.net/questions/283816.
For the real inverse of Kneser's Abel coordinate see §4 of
https://arxiv.org/abs/1006.3981 and §§7.2–7.3, equation (7.1), of
https://hexagonmath.org/pdf/2612.06091v1. Above input 1, only nonnegative
heights occur. The inverse-height identity uniquely determines all values
of A and B used at such inputs.
-/

namespace OMA.S_mo_281619

def domain : Set ℂ := {z | -2 < z.re ∨ z.im ≠ 0}

/-- Standard tetration to base exp q, with its limiting fixed point. -/
def Standard (q : ℝ) (F : ℂ → ℂ) : Prop :=
  F 0 = 1 ∧
  (∀ z ∈ domain, AnalyticAt ℂ F z) ∧
  (∀ z ∈ domain, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧
  (∀ z ∈ domain, F (z+1) = Complex.exp (q * F z)) ∧
  ∃ L : ℂ, 0 < L.im ∧ Complex.log L = q * L ∧
    ∀ x : ℝ, Filter.Tendsto (fun y : ℝ => F (x + Complex.I * y))
      Filter.atTop (nhds L)

/-- Only the inverse on nonnegative heights is needed. -/
def InverseHeight (F : ℂ → ℂ) (A : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → A (F t).re = t

theorem main : ∀ (F G : ℂ → ℂ) (A B : ℝ → ℝ),
    Standard 1 F → Standard (Real.log 2) G → InverseHeight F A → InverseHeight G B →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ ∀ M : ℝ, ∃ x : ℝ,
      M < x ∧ 1 ≤ x ∧ F ((A x + a : ℝ) : ℂ) = G ((B x + b : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_281619
