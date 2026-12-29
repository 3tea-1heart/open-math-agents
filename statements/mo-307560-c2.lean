-- corrects: mo-307560
import Mathlib

/-!
# Solving `g(p) = 1/p^3 + (2/p^2) ∫_p^1 (u - p) g(u) du` for `p > 0`

Source: https://mathoverflow.net/questions/307560
Credit: @yhay81

The question asks to find `g(p)` for `p > 0` from this integral equation. The theorem gives the
complete answer: a real function `g` solves the equation on `p > 0` if and only if
`g(p) = 7/(9 p^3) + 2/9 - 2 log p / (3 p^3)` for every `p > 0`.

The former edition stated only that this function satisfies the equation; it did not state that
there is no other solution, so it did not determine `g`.

Conventions: `IsSolution g` includes that `u ↦ (u - p) g(u)` is integrable between `p` and `1` for
every `p > 0`, so that the integral in the equation is meaningful (Lean gives a non-integrable
function the integral `0`). No continuity or differentiability of `g` is assumed. Values of `g` at
`p ≤ 0` play no role. For `p > 1` the integral from `p` to `1` is the usual oriented integral.

The source also asks how to solve the equation numerically if there is no explicit solution. There
is one, so that conditional question is not treated.

The reduction to a linear differential equation that can be solved exactly is suggested in the
comments by Igor Khavkine and user44191.
-/

namespace OMA.S_mo_307560_c2

/-- `g` solves the integral equation of the source at every `p > 0`, with a convergent integral. -/
def IsSolution (g : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p →
    IntervalIntegrable (fun u => (u - p) * g u) MeasureTheory.volume p 1 ∧
    g p = 1 / p ^ 3 + 2 / p ^ 2 * ∫ u in p..1, (u - p) * g u

theorem main : ∀ g : ℝ → ℝ, IsSolution g ↔
    ∀ p : ℝ, 0 < p → g p = 7 / (9 * p ^ 3) + 2 / 9 - 2 * Real.log p / (3 * p ^ 3) := by
  sorry

end OMA.S_mo_307560_c2
