import FormalConjectures.Mathoverflow.«339137»

-- Reduction Mathoverflow339137.mathoverflow_339137.R4 of Mathoverflow 339137
-- Credit: @adavidzh

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R4
open Mathoverflow339137
open scoped Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic) (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c) (h : R = P * Q) (hR : IsZeroOne R), Nonempty (ℝ[X]) → IsZeroOne P ∧ IsZeroOne Q

/-- Second half. -/
def H2 : Prop :=
  ∀ (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic) (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c) (h : R = P * Q) (hR : IsZeroOne R), ¬ Nonempty (ℝ[X]) → IsZeroOne P ∧ IsZeroOne Q

theorem main : H1 → H2 →
    type_of% @Mathoverflow339137.mathoverflow_339137 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P Q R hP hQ hp hq h hR
  by_cases hc : Nonempty (ℝ[X])
  · exact @h1 P Q R hP hQ hp hq h hR hc
  · exact @h2 P Q R hP hQ hp hq h hR hc

end OMA.R_Mathoverflow339137_mathoverflow_339137_R4
