import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Similarity solutions of the imaginary-time Benjamin–Ono equation

Source: https://mathoverflow.net/questions/132497 (Austen)
Credit: @Polymath45

We use the classical pointwise profile equation. The source gives no growth
or decay condition. As in the proposed formulation by @SirMacke in PR 227793,
the profile is continuous, the Hilbert transform is differentiable and the
truncations are symmetric about x at both ends. The cutoffs tend independently
to zero and infinity. In particular no L² or Hardy class assumption is imposed.

We ask the original question about analytic extension directly. The proof
also gives the Hilbert transform identity, without assuming its equivalence
to extension in this class.
-/

namespace OMA.S_mo_132497

open MeasureTheory Filter Topology Complex

/-- Symmetric principal value of the Hilbert transform at every real point. -/
def IsHilbertTransform (f g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto
    (fun p : ℝ × ℝ => ((1 / Real.pi : ℝ) : ℂ) *
      ∫ y in {y : ℝ | p.1 < |x - y| ∧ |x - y| < p.2}, f y / ((x - y : ℝ) : ℂ))
    (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (g x))

/-- The integrated similarity equation with arbitrary complex constant. -/
def IsSimilaritySolution (f fH : ℝ → ℂ) (c : ℂ) : Prop :=
  Continuous f ∧ IsHilbertTransform f fH ∧ Differentiable ℝ fH ∧
    ∀ z : ℝ, (z : ℂ) * f z + I * f z ^ 2 + 2 * I * deriv fH z = c

/-- Continuous boundary values on the upper (s = 1) or lower (s = -1)
half-plane of a function holomorphic in its interior. -/
def HasExtension (f : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F {z : ℂ | 0 ≤ s * z.im} ∧
    (∀ z : ℂ, 0 < s * z.im → DifferentiableAt ℂ F z) ∧ ∀ x : ℝ, F x = f x

/-- Can a similarity profile fail to be a boundary value on both sides? -/
theorem main : ∃ (f fH : ℝ → ℂ) (c : ℂ), IsSimilaritySolution f fH c ∧
    ¬ HasExtension f 1 ∧ ¬ HasExtension f (-1) := by
  sorry

end OMA.S_mo_132497
