import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonconstant solutions of the weighted cosine equations

Source: https://mathoverflow.net/questions/349838 by Leonardo
Related: Leonardo Alese, Affine Subspaces of Curvature Functions from Closed Planar Curves.
Credit: @Polymath45.

A function on the circle is represented by its periodic lift. The order ∞ is
smooth and ω is real analytic. We require two distinct values of f in the
construction, so constant witnesses do not suffice. This includes the original
nonzero requirement and answers the nonconstant construction part of the brief.
The earlier PR #275363 constructs nonconstant witnesses for odd phases.
There is no symmetry assumption here.
-/

namespace OMA.S_mo_349838
open scoped ContDiff
open Function

theorem main :
    ∀ n : ℕ∞ω, (n = ∞ ∨ n = ω) →
    ∀ θ : ℝ → ℝ, ContDiff ℝ n θ → Periodic θ (2 * Real.pi) →
    ((∫ s in (0:ℝ)..2 * Real.pi, Complex.exp ((θ s : ℂ) * Complex.I)) = 0 ↔
      ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f (2 * Real.pi) ∧
        (∃ x y, f x ≠ f y) ∧
        ∀ m : ℕ, (∫ s in (0:ℝ)..2 * Real.pi,
          Complex.exp ((θ s : ℂ) * Complex.I) * (Real.cos ((m:ℝ) * f s) : ℂ)) = 0) := by
  sorry

end OMA.S_mo_349838
