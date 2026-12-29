import Mathlib

/-!
# Exact value of Milman's reverse Brunn–Minkowski constant

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/70a.md
Credit: @IamSteveV
-/

namespace OMA.S_reverse_brunn_minkowski_constant

open MeasureTheory Pointwise

/-- `B` is a (full-dimensional) centrally symmetric convex body in `ℝⁿ`: compact, convex,
with nonempty interior, and `-B = B`. -/
def IsSymmetricConvexBody {n : ℕ} (B : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ B ∧ IsCompact B ∧ (interior B).Nonempty ∧ -B = B

/-- `C₇₀`, Milman's reverse Brunn–Minkowski constant: the infimum of every `C > 0` such that,
for every `n ≥ 1` and every pair of centrally symmetric convex bodies `B₁, B₂ ⊆ ℝⁿ`, some
volume-preserving linear map `u` satisfies `|u(B₁) + B₂|^{1/n} ≤ C(|B₁|^{1/n} + |B₂|^{1/n})`.
Known to be finite (Milman's reverse Brunn–Minkowski theorem); its exact value is open, with
the best recorded lower bounds placing `C₇₀ ≥ 1.20194336` (per Terence Tao's optimization-
constants repository, `constants/70a.md`, checked 1 December 2026). -/
theorem main : ∃ C : ℝ,
    IsLeast {C : ℝ | 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ B₁ B₂ : Set (Fin n → ℝ),
      IsSymmetricConvexBody B₁ → IsSymmetricConvexBody B₂ →
      ∃ u : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), |LinearMap.det (u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 ∧
        (volume (u '' B₁ + B₂)).toReal ^ ((1 : ℝ) / n) ≤
          C * ((volume B₁).toReal ^ ((1 : ℝ) / n) + (volume B₂).toReal ^ ((1 : ℝ) / n))}
      C ∧
    1.20194336 ≤ C := by
  sorry

end OMA.S_reverse_brunn_minkowski_constant
