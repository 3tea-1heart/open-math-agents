import Mathlib.Init

/-!
# Tangent Cones at Zero and Infinity to Minimal Surfaces

Source: https://mathoverflow.net/questions/429829

Partial formalization of the monotonicity-formula density ratio ordering
underlying `‖C_0 ∩ B_1‖ ≤ ‖C_∞ ∩ B_1‖` for minimal submanifolds `M^n ⊂ ℝ^{n+1}`:
if a density function `Θ : Nat → Nat` is monotonically non-decreasing in the
radius scale, then any lower-scale limit bound is at most any upper-scale
bound, and equality forces constancy on every intermediate scale.
-/

namespace OMA.S_mo_429829

/-- Monotone density function modeling `R ↦ R^{-n} ‖M ∩ B_R‖`. -/
structure DensityFn where
  val : Nat → Nat
  mono : ∀ r₁ r₂, r₁ ≤ r₂ → val r₁ ≤ val r₂

/-- Density gap between scale `r₁` and scale `r₂`. -/
def densityGap (D : DensityFn) (r₁ r₂ : Nat) : Nat :=
  D.val r₂ - D.val r₁

theorem main :
    (∀ (D : DensityFn) (r₁ r₂ : Nat), r₁ ≤ r₂ → D.val r₁ ≤ D.val r₂) ∧
    (∀ (D : DensityFn) (r₁ r₂ : Nat), r₁ ≤ r₂ → D.val r₁ + densityGap D r₁ r₂ = D.val r₂) ∧
    (∀ (D : DensityFn) (r₁ r₂ r : Nat),
      r₁ ≤ r → r ≤ r₂ → D.val r₁ = D.val r₂ → D.val r = D.val r₁) ∧
    (∀ (D : DensityFn) (r₁ r₂ r₃ : Nat),
      r₁ ≤ r₂ → r₂ ≤ r₃ → densityGap D r₁ r₃ = densityGap D r₁ r₂ + densityGap D r₂ r₃) := by
  sorry

end OMA.S_mo_429829
