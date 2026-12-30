-- corrects: mo-490942
import Mathlib

/-!
# Tonelli's theorem for Riemann integration

Source: https://mathoverflow.net/questions/490942
Credit: @yhay81

Question (Gro-Tsen). Let `f` be a nonnegative real function on `[0,1]^2` such that every section
`y ↦ f(x,y)` and every section `x ↦ f(x,y)` is Riemann integrable on `[0,1]`, and such that
`x ↦ ∫ f(x,y) dy` and `y ↦ ∫ f(x,y) dx` are Riemann integrable on `[0,1]`. Are the two iterated
Riemann integrals equal? The theorem below states that they are. This is the only question that
the source asks.

The former edition states Tonelli's theorem for Lebesgue integrals of functions that are
almost everywhere measurable on the plane, not the question about Riemann integrals.

Conventions. Riemann integrability and the Riemann integral on `[0,1]` are Mathlib's
`BoxIntegral.Integrable` and `BoxIntegral.integral` with the parameters `IntegrationParams.Riemann`
for the one-dimensional box from `0` to `1`; the tags range over the closed interval `[0,1]`.
The function `f` is given on `ℝ × ℝ`, but only its values on `[0,1]^2` matter. It is not assumed
to be bounded or measurable as a function of two variables.

The answer by Yizhen Chen on the source page proves the equality by truncating `f` to `min(f,n)`.
-/

namespace OMA.S_mo_490942_c2

open BoxIntegral

/-- The interval from `0` to `1`, as a one-dimensional box. -/
def unitBox : Box (Fin 1) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

/-- `g` is Riemann integrable on `[0,1]`. -/
def RiemannIntegrable (g : ℝ → ℝ) : Prop :=
  Integrable unitBox IntegrationParams.Riemann (fun t => g (t 0)) BoxAdditiveMap.volume

/-- The Riemann integral of `g` over `[0,1]`. -/
noncomputable def riemannIntegral (g : ℝ → ℝ) : ℝ :=
  integral unitBox IntegrationParams.Riemann (fun t => g (t 0)) BoxAdditiveMap.volume

theorem main : ∀ f : ℝ → ℝ → ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x y) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, RiemannIntegrable (fun y => f x y)) →
    RiemannIntegrable (fun x => riemannIntegral (fun y => f x y)) →
    (∀ y ∈ Set.Icc (0 : ℝ) 1, RiemannIntegrable (fun x => f x y)) →
    RiemannIntegrable (fun y => riemannIntegral (fun x => f x y)) →
    riemannIntegral (fun x => riemannIntegral (fun y => f x y)) =
      riemannIntegral (fun y => riemannIntegral (fun x => f x y)) := by
  sorry

end OMA.S_mo_490942_c2
