-- corrects: mo-109471
import Mathlib

/-!
# Expectation of a multivariate Gaussian vector over a plane

Source: https://mathoverflow.net/questions/109471
Credit: @yhay81

The question: for `X` with law `N(0, Σ)`, a given vector `b` and a scalar `c`, is there a closed form for
`E[X | Xᵀb = c]`? The statement below gives the closed form `(c / bᵀΣb) Σb`.

The event `Xᵀb = c` has probability zero, so the statement gives the value in three standard senses.
1. The conditional expectation of `X` given the random variable `Xᵀb` is `(Xᵀb / bᵀΣb) Σb` almost surely.
2. For every `c`, the elementary conditional expectation of `X` given `|Xᵀb - c| < ε` (an event of positive
   probability) tends to `(c / bᵀΣb) Σb` as `ε → 0`, `ε > 0`.
3. If `Σ` is positive definite, then for every `c` and every parametrization
   `x(t) = a₀ + t₁a₁ + ... + tₙ₋₁aₙ₋₁` of the plane `xᵀb = c`, as in the question, the integral of `x(t) f(x(t))`
   divided by the integral of `f(x(t))` is `(c / bᵀΣb) Σb`, where `f` is the density of `N(0, Σ)`.
   The question writes only the first integral; the division is the normalization of the conditional density.

Conventions: `Σ` (written `S`) is positive semidefinite, and `bᵀΣb > 0`. The only excluded case is `bᵀΣb = 0`, where
`Xᵀb = 0` almost surely; for positive definite `Σ` this is just `b = 0`. The law `N(0, Σ)` is Mathlib's
`multivariateGaussian 0 S`.

The question also asks whether a specific parametrization simplifies the computation. This is not stated separately.
In a comment, Arthur B answers the question with yes and a link; the formula is not written on the page.

The former edition stated an identity for the orthogonal projection onto a hyperplane, without a Gaussian law, a
covariance matrix or a conditional expectation.
-/

namespace OMA.S_mo_109471_c2

open MeasureTheory ProbabilityTheory Matrix Filter Topology

/-- The closed form `(c / bᵀΣb) Σb`. -/
noncomputable def closedForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (c / (b ⬝ᵥ S *ᵥ b)) • WithLp.toLp 2 (S *ᵥ b)

/-- The density of `N(0, Σ)` for a positive definite `Σ`. -/
noncomputable def density {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (√((2 * Real.pi) ^ n * S.det))⁻¹ * Real.exp (-(x ⬝ᵥ S⁻¹ *ᵥ x) / 2)

/-- The point `a₀ + t₁a₁ + ... + tₙ₋₁aₙ₋₁`. -/
noncomputable def planePoint {n : ℕ} (a₀ : EuclideanSpace ℝ (Fin n)) (a : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (t : Fin (n - 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  a₀ + ∑ i, t i • a i

theorem main : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
    S.PosSemidef → 0 < b ⬝ᵥ S *ᵥ b →
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → EuclideanSpace ℝ (Fin n)), Measurable X → HasLaw X (multivariateGaussian 0 S) P →
      P[X | MeasurableSpace.comap (fun ω ↦ X ω ⬝ᵥ b) inferInstance]
          =ᵐ[P] (fun ω ↦ closedForm S b (X ω ⬝ᵥ b)) ∧
      ∀ c : ℝ, (∀ ε : ℝ, 0 < ε → 0 < P {ω | |X ω ⬝ᵥ b - c| < ε}) ∧
        Tendsto (fun ε : ℝ ↦ ∫ ω, X ω ∂(cond P {ω | |X ω ⬝ᵥ b - c| < ε})) (𝓝[>] 0)
          (𝓝 (closedForm S b c))) ∧
    (S.PosDef → ∀ (c : ℝ) (a₀ : EuclideanSpace ℝ (Fin n)) (a : Fin (n - 1) → EuclideanSpace ℝ (Fin n)),
      a₀ ⬝ᵥ b = c → LinearIndependent ℝ a → (∀ i, a i ⬝ᵥ b = 0) →
      0 < ∫ t, density S (planePoint a₀ a t) ∧
      (∫ t, density S (planePoint a₀ a t))⁻¹ • ∫ t, density S (planePoint a₀ a t) • planePoint a₀ a t
        = closedForm S b c) := by
  sorry

end OMA.S_mo_109471_c2
