import Mathlib

/-!
# Exact value of the signed third autocorrelation constant

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/1d.md
Credit: @IamSteveV
-/

namespace OMA.S_signed_third_autocorrelation_constant

open MeasureTheory

/-- `f` vanishes outside `[-1/4, 1/4]`. -/
def SupportedOnQuarter (f : ℝ → ℝ) : Prop :=
  ∀ x, x ∉ Set.Icc (-(1 : ℝ) / 4) (1 / 4) → f x = 0

/-- The autoconvolution `f * f`, as the usual convolution integral over `ℝ`. -/
noncomputable def AutoConv (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f x * f (t - x)

/-- `M` is an essential upper bound for `|g|` almost everywhere. -/
def IsEssAbsBound (g : ℝ → ℝ) (M : ℝ) : Prop := ∀ᵐ t ∂(volume : Measure ℝ), |g t| ≤ M

/-- `C` is the signed third autocorrelation constant: the largest real `C` such that, for every
real-valued `f ∈ L¹(ℝ)` supported on `[-1/4, 1/4]`, `‖f*f‖_{L^∞(ℝ)} ≥ C·(∫ f)²`, stated via the
characterising property of the essential supremum (so the right side may be `+∞`): `C·(∫ f)²`
is below every essential upper bound of `|f*f|`. -/
theorem main : ∃ C : ℝ,
    IsGreatest
      {c : ℝ | ∀ f : ℝ → ℝ, Integrable f volume → SupportedOnQuarter f →
        ∀ M : ℝ, IsEssAbsBound (AutoConv f) M →
          c * (∫ x in Set.Icc (-(1 : ℝ) / 4) (1 / 4), f x) ^ 2 ≤ M}
      C ∧
    1.333333333441 < C ∧ C < 1.451300424491136 := by
  sorry

end OMA.S_signed_third_autocorrelation_constant
