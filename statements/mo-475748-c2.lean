-- corrects: mo-475748
import Mathlib

/-!
# Bounding the norm of a sum of fourth-order Gaussian vectors

Source: https://mathoverflow.net/questions/475748
Credit: @yhay81

The source takes independent vectors `a_1, ..., a_n` in `ℝ^k` with law `N(0, Σ)`, where
`Σ = diag(λ_1, ..., λ_k)` and `λ_1 ≥ ... ≥ λ_k`. It asks whether there are positive constants
`c₁, c₂` with `P(‖∑ i, ‖a_i‖² a_i a_iᵀ‖ ≤ c₁ n λ_1) ≥ c₂` (spectral norm), and in an update whether
a bound of order `n λ_1` without `k` holds if `k = O(n)`. The theorem answers both questions: no.

What was wrong with the former edition: it asserted the bound with constants that serve all scales
of `Σ` at once. The matrix is quadratic in `Σ` and `n λ_1` is linear in `Σ`, so that assertion
already fails by replacing `Σ` with `t Σ`, which says nothing about the growth in `n` and `k`.

This edition fixes the largest eigenvalue: `λ_1 = L` for an arbitrary `L > 0`, and the constants may
depend on `L`. So rescaling plays no role, and it makes no difference whether the right-hand side is
read as `c₁ n λ_1` or, homogeneously, as `c₁ n λ_1²`. The bound fails for every `L`, hence also
with constants that serve all `L`.

Conventions. The constants do not depend on `n`, `k` or the other eigenvalues. `n` and `k` are
positive and the eigenvalues are nonnegative. The sample is the product of `n` copies of Mathlib's
`multivariateGaussian 0 (diagonal lam)`. In the second part `k = O(n)` is `k ≤ K n` for an arbitrary
`K > 0`; the constants may depend on `K`, and the bound is only demanded for `n ≥ N`, with `N` of
one's choice.

Idea of the proof: take `Σ = L I`. The norm is at least the trace divided by `k`, which is of order
`n k L²` with high probability. That the matrix should be larger than `∑ i, a_i a_iᵀ` by about the
factor `tr Σ` was pointed out by Mark Schultz-Wu in a comment to the question.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_475748_c2

/-- The joint law of `n` independent vectors with law `N(0, diag lam)`. -/
noncomputable def sampleLaw (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin k)) :=
  Measure.pi fun _ => multivariateGaussian 0 (diagonal lam)

/-- The matrix `∑ i, ‖a_i‖² a_i a_iᵀ`. -/
noncomputable def fourthOrderSum {n k : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ i, ‖a i‖ ^ 2 • vecMulVec (a i) (a i)

/-- `P(‖∑ i, ‖a_i‖² a_i a_iᵀ‖ ≤ c₁ n λ_1) ≥ c₂` for all `λ_1 ≥ ... ≥ λ_k ≥ 0` with `λ_1 = L`.
The matrix norm is the spectral norm. -/
def BoundAt (L c₁ c₂ : ℝ) (n k : ℕ) : Prop :=
  ∀ (hk : 0 < k) (lam : Fin k → ℝ), Antitone lam → (∀ j, 0 ≤ lam j) → lam ⟨0, hk⟩ = L →
    c₂ ≤ (sampleLaw n lam).real {a | ‖fourthOrderSum a‖ ≤ c₁ * n * lam ⟨0, hk⟩}

theorem main :
    (∀ L : ℝ, 0 < L → ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n k : ℕ, 0 < n → 0 < k → BoundAt L c₁ c₂ n k) ∧
    (∀ L K : ℝ, 0 < L → 0 < K → ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → 0 < n → 0 < k → (k : ℝ) ≤ K * n → BoundAt L c₁ c₂ n k) := by
  sorry

end OMA.S_mo_475748_c2
