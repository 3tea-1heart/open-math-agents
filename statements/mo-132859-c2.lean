-- corrects: mo-132859
import Mathlib

/-!
# Real quadratics and cubics with all roots inside the unit disc

Source: https://mathoverflow.net/questions/132859
Credit: @yhay81

The source asks, for polynomials with real coefficients of second and third degree, to find the
restrictions on the coefficients under which the roots are less than unity.

The former edition gave the restrictions for degree two only and left out degree three. This
edition gives, for each of the two degrees, conditions on the coefficients that are necessary and
sufficient.

Conventions. As in the tests named in the source, `less than unity` refers to the modulus of the
roots, and all complex roots are meant. The leading coefficient is nonzero, of either sign, so
that the degree is exactly two or three.

Not treated: whether the results of Samuelson and Marden are independent from the Jury-Cohn test,
whether the task is more difficult than manipulating the coefficients of a quadratic, whether
a result on this is already in the literature, and the asker's comment about perturbing roots of
modulus exactly one.
-/

namespace OMA.S_mo_132859_c2

theorem main :
    (∀ a₂ a₁ a₀ : ℝ, a₂ ≠ 0 →
      ((∀ z : ℂ, (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < |a₂| ∧ |a₁| < |a₂ + a₀|)) ∧
    (∀ a₃ a₂ a₁ a₀ : ℝ, a₃ ≠ 0 →
      ((∀ z : ℂ, (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → ‖z‖ < 1) ↔
        |a₀| < |a₃| ∧ |a₂ + a₀| < |a₃ + a₁| ∧ |a₀ * a₂ - a₁ * a₃| < a₃ ^ 2 - a₀ ^ 2)) := by
  sorry

end OMA.S_mo_132859_c2
