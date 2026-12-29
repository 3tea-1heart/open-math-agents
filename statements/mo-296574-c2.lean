-- corrects: mo-296574
import Mathlib

/-!
# Convergence in the local Hardy spaces of the upper half plane

Source: https://mathoverflow.net/questions/296574
Credit: @yhay81

The source asks whether convergence in `H^p_loc` of the upper half plane implies convergence in
`H^q_loc` for `q ≤ p`, and how the exponents `1` and `∞` fit into this scheme.

Asked what `H^p_loc` means, the asker (Heins Siedentopf) wrote in a comment that one considers compact
sets `[y₁, y₂] × [x₁, x₂]` contained in the upper half plane, and the norm on those sets.
The former edition used instead the supremum over all heights `y > 0`, so its sets were not compact
subsets of the half plane, and its convergence was a different one.

The comment does not say which norm is taken on a rectangle, so both readings are stated:
* `hardyNorm`, the Hardy norm restricted to the rectangle: the supremum over the heights
  `y ∈ [y₁, y₂]` of the `L^p` norm of `x ↦ g (x + i y)` on `[x₁, x₂]`;
* `areaNorm`, the `L^p` norm for the area measure on the rectangle.

Statement: for holomorphic functions on the upper half plane and for all exponents `p` and `q` in
`[1, ∞]`, convergence for `p` implies convergence for `q`, in each reading. So the answer to the
question is yes for `q ≤ p`, the exponents `1` and `∞` are no exception, and the order of `p` and `q`
does not matter. Here `this scheme` is read as the implication between the exponents, not as the
isomorphism of `L^p` of the line with `H^p`, `p > 1`, which the source quotes as known.
The members of `H^p_loc` are taken to be the holomorphic functions on the half plane; their norms on
compact rectangles are finite. Exponents below `1` are not treated.

Proof: the mean value property bounds a holomorphic function on a rectangle by its area `L^1` norm on a
slightly larger one, and Hölder's inequality, which the source mentions, gives the rest.
-/

namespace OMA.S_mo_296574_c2

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The Hardy norm on a rectangle: supremum over the heights of the `L^p` norms of the slices. -/
noncomputable def hardyNorm (p : ℝ≥0∞) (g : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ Icc y₁ y₂,
    eLpNorm (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) p (volume.restrict (Icc x₁ x₂))

/-- The `L^p` norm on a rectangle for the area measure. -/
noncomputable def areaNorm (p : ℝ≥0∞) (g : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ≥0∞ :=
  eLpNorm g p (volume.restrict (Icc x₁ x₂ ×ℂ Icc y₁ y₂))

/-- Convergence of `F n` to `f` in the given norm on every compact rectangle
`[x₁, x₂] × [y₁, y₂]` contained in the open upper half plane. -/
def ConvergesLoc (N : (ℂ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ≥0∞) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ < x₂ → 0 < y₁ → y₁ < y₂ →
    Tendsto (fun n => N (F n - f) x₁ x₂ y₁ y₂) atTop (𝓝 0)

theorem main : ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
    ∀ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (F n) {z : ℂ | 0 < z.im}) →
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
      (ConvergesLoc (hardyNorm p) F f → ConvergesLoc (hardyNorm q) F f) ∧
      (ConvergesLoc (areaNorm p) F f → ConvergesLoc (areaNorm q) F f) := by
  sorry

end OMA.S_mo_296574_c2
