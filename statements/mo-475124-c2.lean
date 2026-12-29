-- corrects: mo-475124
import Mathlib

/-!
# Moments of a normalized two-dimensional Gaussian vector

Source: https://mathoverflow.net/questions/475124
Credit: @yhay81

The first question of the source: let `x = (x₁, x₂)` be a real Gaussian vector with mean `0` and
covariance matrix `Σ`. What is a closed form for the expectation of `x₁ x₂ / (x₁² + x₂²)`?

The first conjunct below is the closed form `σ₁₂ / (√λ₁ + √λ₂)²`, where `λ₁`, `λ₂` are the
eigenvalues of `Σ`. The asker, user3826143, gives this value in the first update of the question.
The other conjuncts are the remaining formulas of the first two updates, again for dimension two:
the expectations of `y₁²` and `y₂²`, and the five fourth moments of `y = x / √(x₁² + x₂²)`
expressed through the second moments of `y`.

The former edition stated the mean and the variance of a one-dimensional Gaussian; no normalized
vector occurred in it.

Conventions: indices start at `0`, so `x 0`, `x 1`, `S 0 1` are `x₁`, `x₂`, `σ₁₂`. The matrix `S`
is any nonzero positive semidefinite matrix, which includes all positive definite ones. For `S = 0`
the vector is `0` almost surely and the quotient has no meaning, so this case is excluded.

Not treated: the question whether, in dimension `n`, the expectation of `y₁ y₂ y₃ y₄` can be
expressed through the expectations of `yᵢ yⱼ`, and the hope for such formulas for all moments in
all dimensions.
-/

namespace OMA.S_mo_475124_c2

open MeasureTheory ProbabilityTheory

/-- The `i`-th coordinate of the normalized vector `x / √(x₁² + x₂²)`. -/
noncomputable def y (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x i / √(x 0 ^ 2 + x 1 ^ 2)

/-- The expectation of `f x` when `x` is Gaussian with mean `0` and covariance matrix `S`. -/
noncomputable def E (S : Matrix (Fin 2) (Fin 2) ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x, f x ∂(multivariateGaussian 0 S)

/-- The closed form of the expectation of `x₁ x₂ / (x₁² + x₂²)`, and the other second and fourth
moments of the normalized vector. -/
theorem main : ∀ (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef), S ≠ 0 →
    E S (fun x => x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) =
      S 0 1 / (√(hS.isHermitian.eigenvalues 0) + √(hS.isHermitian.eigenvalues 1)) ^ 2 ∧
    E S (fun x => x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) =
      (S 0 0 + √(hS.isHermitian.eigenvalues 0 * hS.isHermitian.eigenvalues 1)) /
        (√(hS.isHermitian.eigenvalues 0) + √(hS.isHermitian.eigenvalues 1)) ^ 2 ∧
    E S (fun x => x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) =
      (S 1 1 + √(hS.isHermitian.eigenvalues 0 * hS.isHermitian.eigenvalues 1)) /
        (√(hS.isHermitian.eigenvalues 0) + √(hS.isHermitian.eigenvalues 1)) ^ 2 ∧
    E S (fun x => y 0 x ^ 2 * y 1 x ^ 2) =
      1 / 2 * E S (fun x => y 0 x * y 1 x) ^ 2 +
        1 / 2 * (E S (fun x => y 0 x ^ 2) * E S (fun x => y 1 x ^ 2)) ∧
    E S (fun x => y 0 x ^ 3 * y 1 x) =
      E S (fun x => y 0 x ^ 2) * E S (fun x => y 0 x * y 1 x) ∧
    E S (fun x => y 0 x * y 1 x ^ 3) =
      E S (fun x => y 0 x * y 1 x) * E S (fun x => y 1 x ^ 2) ∧
    E S (fun x => y 0 x ^ 4) =
      E S (fun x => y 0 x ^ 2) ^ 2 + 1 / 2 * (E S (fun x => y 0 x ^ 2) * E S (fun x => y 1 x ^ 2)) -
        1 / 2 * E S (fun x => y 0 x * y 1 x) ^ 2 ∧
    E S (fun x => y 1 x ^ 4) =
      E S (fun x => y 1 x ^ 2) ^ 2 + 1 / 2 * (E S (fun x => y 0 x ^ 2) * E S (fun x => y 1 x ^ 2)) -
        1 / 2 * E S (fun x => y 0 x * y 1 x) ^ 2 := by
  sorry

end OMA.S_mo_475124_c2
