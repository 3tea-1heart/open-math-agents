-- corrects: mo-75496
import Mathlib

/-!
# The functions `f` on `SL(2, ℝ)` for which `g ↦ |f| ∗ g` is bounded on `L^p` form a Banach algebra

Source: https://mathoverflow.net/questions/75496
Credit: @yhay81

The question. For a measurable function `f` on a locally compact unimodular group `G`, let `T_f` be the operator
`T_f g = |f| ∗ g`. The source says: on `ℝⁿ` the set of measurable `f` for which `T_f` is bounded from `L^p` to `L^p` is `L¹`,
a Banach algebra; on `G = SL(2, ℝ)` this set can be bigger than `L¹`. Is the set still a Banach algebra
for `G = SL(2, ℝ)`? This is the only question of the source. The edition states the positive answer.

The former edition stated the elementary inequality `ab ≤ a^p/p + b^q/q`; the group, the operator `T_f`
and the Banach algebra did not occur in it.

Conventions.
* `μ` is any Haar measure on `SL(2, ℝ)`, and `(f ∗ g)(x) = ∫ f(y) g(y⁻¹x) dμ(y)`.
* The question does not specify `p`; the statement covers every `p` with `1 ≤ p ≤ ∞`.
* Functions are complex valued and are identified when they agree almost everywhere (`G →ₘ[μ] ℂ`).
* `BoundedBy μ p f C` says that for each `g` in `L^p` the integral defining `T_f g (x)` converges absolutely for
  almost every `x`, and that the `L^p` norm of `T_f g` is at most `C` times that of `g`.
* The source names neither the norm nor the product. Here the norm of `f` is the operator norm of `T_f`, that is,
  the least constant `C` with `BoundedBy μ p f C`, and the product is convolution. The sum and the scalar multiples
  are the pointwise ones (`ι` is linear).
* A Banach algebra is a complete normed complex algebra with `‖a * b‖ ≤ ‖a‖ * ‖b‖`; no unit is required.

The proof rests on `|f ∗ h| ≤ |f| ∗ |h|`, Tonelli's theorem and monotone convergence. It does not use the Kunze–Stein
theorem, which the comments mention for `SL(2, ℝ)`.
-/

open MeasureTheory
open scoped ENNReal NNReal MatrixGroups

namespace OMA.S_mo_75496_c2

/-- The convolution `(f ∗ g)(x) = ∫ f(y) g(y⁻¹x) dμ(y)`. -/
noncomputable def conv {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (f g : G → ℂ) : G → ℂ :=
  fun x => ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- The integral defining `(f ∗ g)(x)` converges absolutely for almost every `x`. -/
def ConvExists {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (f g : G → ℂ) : Prop :=
  ∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ

/-- The operator `T_f g = |f| ∗ g` is defined on `L^p` and is bounded from `L^p` to `L^p` with constant `C`. -/
def BoundedBy {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G) (p : ℝ≥0∞) (f : G → ℂ) (C : ℝ≥0) :
    Prop :=
  ∀ g : G → ℂ, MemLp g p μ →
    ConvExists μ (fun y => (‖f y‖ : ℂ)) g ∧
      eLpNorm (conv μ (fun y => (‖f y‖ : ℂ)) g) p μ ≤ C * eLpNorm g p μ

/-- For every Haar measure on `SL(2, ℝ)` and every `1 ≤ p ≤ ∞`, the set of (classes of) measurable functions `f`
with `T_f` bounded on `L^p` is a complex Banach algebra: it is the image of a Banach algebra `B` under an
injective linear map `ι` that turns the product into convolution and the norm into the operator norm. -/
theorem main : ∀ [MeasurableSpace SL(2, ℝ)] [BorelSpace SL(2, ℝ)] (μ : Measure SL(2, ℝ)) [μ.IsHaarMeasure]
    (p : ℝ≥0∞), 1 ≤ p →
    ∃ (B : Type) (_ : NonUnitalNormedRing B) (_ : NormedSpace ℂ B) (_ : IsScalarTower ℂ B B)
      (_ : SMulCommClass ℂ B B) (_ : CompleteSpace B) (ι : B →ₗ[ℂ] (SL(2, ℝ) →ₘ[μ] ℂ)),
      Function.Injective ι ∧
      Set.range ι = {f : SL(2, ℝ) →ₘ[μ] ℂ | ∃ C : ℝ≥0, BoundedBy μ p f C} ∧
      (∀ a b : B, ConvExists μ (ι a) (ι b) ∧ ι (a * b) =ᵐ[μ] conv μ (ι a) (ι b)) ∧
      ∀ a : B, IsLeast {C : ℝ≥0 | BoundedBy μ p (ι a) C} ‖a‖₊ := by
  sorry

end OMA.S_mo_75496_c2
