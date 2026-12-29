-- corrects: mo-331428
import Mathlib

/-!
# Reducing a real quartic to even form by a fractional linear substitution

Source: https://mathoverflow.net/questions/331428 (asked by Paul Ivanov)
Credit: @yhay81

The source asks for a proof that a real quartic
`P(x) = a (x^2 + p₁ x + q₁) (x^2 + p₂ x + q₂)` takes the form
`(M₁ + N₁ t^2) (M₂ + N₂ t^2) / (γ t + 1)^4` after a substitution `x = (α t + β) / (γ t + 1)`.

Conventions. `a ≠ 0`, since `P` has degree four. The substitution is not constant, that is
`α - β γ ≠ 0`; with a constant substitution the claim would be trivial. The identity is required for
every real `t` with `γ t + 1 ≠ 0`. The `Mᵢ` and `Nᵢ` may be any real
numbers; the source puts no condition on them.

The former edition states the claim for all quartics. It is false only because of the degenerate
quartics with a triple root and a different simple root, such as `x^3 (x - 1)`. This edition decides
every case: the reduction is possible if and only if `P` has no real root of multiplicity exactly
three. In particular it is possible when `P` has a non-real root, and when `P` has four distinct
real roots. The source asks for help in the case that all four roots are real.

The answer of Iosif Pinelis names two distinct double roots as the only exception. With the
conventions above that case is possible: `x = t / (t + 1)` gives `x^2 (x - 1)^2 = t^2 / (t + 1)^4`.
The idea of diagonalizing both quadratic factors simultaneously is in the answer of
Stanley Yao Xiao.
-/

namespace OMA.S_mo_331428_c2

open Polynomial

/-- Some non-constant substitution `x = (α t + β) / (γ t + 1)` turns `P(x)` into
`(M₁ + N₁ t^2) (M₂ + N₂ t^2) / (γ t + 1)^4`. -/
def ReducesToEvenForm (P : ℝ[X]) : Prop :=
  ∃ α β γ M₁ N₁ M₂ N₂ : ℝ, α - β * γ ≠ 0 ∧
    ∀ t : ℝ, γ * t + 1 ≠ 0 →
      P.eval ((α * t + β) / (γ * t + 1)) =
        ((M₁ + N₁ * t ^ 2) * (M₂ + N₂ * t ^ 2)) / (γ * t + 1) ^ 4

theorem main : ∀ (P : ℝ[X]) (a p₁ q₁ p₂ q₂ : ℝ), a ≠ 0 →
    P = C a * (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂) →
    (ReducesToEvenForm P ↔ ∀ r : ℝ, P.rootMultiplicity r ≠ 3) := by
  sorry

end OMA.S_mo_331428_c2
