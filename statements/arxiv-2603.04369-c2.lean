-- corrects: arxiv-2603.04369
import Mathlib

/-!
# Singular Fisher information of sine-skewed models on the d-dimensional torus

Source: https://arxiv.org/abs/2603.04369
Credit: @yhay81

The paper of E. Schutte, S. Loizidou and V. Laheurte calls it an open question to determine for which
sine-skewed models on the d-dimensional torus the Fisher information matrix is singular in the vicinity
of symmetry. The model is f(θ - μ) (1 + ∑ j, lam j * sin (θ j - μ j)) with ∑ j, |lam j| ≤ 1, where the
base density f is 2π-periodic in each coordinate, symmetric about 0, almost everywhere positive,
differentiable, and has integral 1 over [-π, π)^d.

The statement below is the characterization of their Theorem 1, with a nonzero vector α: the matrix is
singular if and only if there are α ≠ 0 and γ such that h(x) = f(x) exp(∑ i, γ i * cos (x i)) satisfies
h(θ - μ + t α) = h(θ - μ) for all real t and all θ in [-π, π)^d.

What changed. The former edition asks that every coordinate of α is nonzero. The printed theorem has
the words `with α_i ≠ 0 for i ∈ {1, …, d}`. Read as `for every i`, it fails for d = 2 and a density
proportional to exp(cos(2 θ_2)), where α = (1, 0) works but no α with two nonzero coordinates does; the
review of the former edition points to such an example. The proof in the paper starts from
coefficients that are `not all equal to 0`. The former edition also has no hypothesis that the
integrals defining the matrix converge.

Conventions. As in the paper, the parameters are the location μ and the skewness lam, other parameters
are left out, and the score is evaluated at lam = 0. Here the score is defined by the partial
derivatives of the log-density with respect to μ i and lam j, and the matrix by the expectations of
the products of two scores (points where the density is 0 contribute 0). The last hypothesis, that
these products are integrable, is not written in the paper; it says that the matrix exists, and it
holds when f is positive everywhere and continuously differentiable. The periodic function f is
differentiable on the whole space. For d = 0 both sides are false.

Not treated: the particular distributions that the paper examines, and its suggestion to look for
other skewing mechanisms.

The argument follows the paper (linear dependence of the scores, then characteristics); the proof
also treats the coordinates with α i = 0.
-/

namespace OMA.S_arxiv_2603_04369_c2

open MeasureTheory

/-- The box `[-π, π)^d`. -/
def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Ico (-Real.pi) Real.pi

/-- The sine-skewed density with base density `f`, location `μ` and skewness `lam`. -/
noncomputable def skewed {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ lam θ : Fin d → ℝ) : ℝ :=
  f (θ - μ) * (1 + ∑ j, lam j * Real.sin (θ j - μ j))

/-- The score at `lam = 0`: the partial derivatives of the log-density in the coordinates of the
location (left summand) and of the skewness (right summand). -/
noncomputable def score {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ θ : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ
  | .inl i => deriv (fun u : ℝ => Real.log (skewed f (Function.update μ i u) 0 θ)) (μ i)
  | .inr j => deriv (fun u : ℝ => Real.log (skewed f μ (Function.update 0 j u) θ)) 0

/-- The Fisher information matrix for location and skewness at `lam = 0`. -/
noncomputable def fisher {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.of fun a b => ∫ θ in box d, score f μ θ a * score f μ θ b * skewed f μ 0 θ

/-- The function `f(x) exp(∑ i, γ i * cos (x i))`. -/
noncomputable def h {d : ℕ} (f : (Fin d → ℝ) → ℝ) (γ x : Fin d → ℝ) : ℝ :=
  f x * Real.exp (∑ i, γ i * Real.cos (x i))

theorem main : ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ) (μ : Fin d → ℝ),
    (∀ᵐ θ ∂(volume.restrict (box d)), 0 < f θ) →
    (∀ (θ : Fin d → ℝ) (k : Fin d → ℤ), f (fun i => θ i + 2 * Real.pi * k i) = f θ) →
    (∀ θ, f (-θ) = f θ) →
    ∫ θ in box d, f θ = 1 →
    Differentiable ℝ f →
    (∀ a b, IntegrableOn (fun θ => score f μ θ a * score f μ θ b * skewed f μ 0 θ) (box d)) →
    ((fisher f μ).det = 0 ↔
      ∃ α γ : Fin d → ℝ, α ≠ 0 ∧
        ∀ (t : ℝ), ∀ θ ∈ box d, h f γ (θ - μ + t • α) = h f γ (θ - μ)) := by
  sorry

end OMA.S_arxiv_2603_04369_c2
