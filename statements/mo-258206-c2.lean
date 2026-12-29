-- corrects: mo-258206
import Mathlib

/-!
# Three algebraicity conjectures for Gauss hypergeometric values

Source: https://mathoverflow.net/questions/258206
Credit: @sachmeetsb

Each family is required to produce algebraic pairs for every integer N > 1
and infinitely many distinct pairs overall. In III we take the positive real
root used in the examples and require its existence at each N. Euler's integral
evaluates the hypergeometric function also at the negative arguments outside
the disc of convergence of its series.
-/

namespace OMA.S_mo_258206_c2

open Complex
open scoped Real

/-- `₂F₁(a, a; a + 1/2; z)` on `ℂ \ [1, ∞)`, by Euler's integral
`Γ(a + 1/2)/(Γ(a)Γ(1/2)) ∫₀¹ t^(a-1) (1-t)^(-1/2) (1 - z t)^(-a) dt`. -/
noncomputable def F (a : ℝ) (z : ℂ) : ℂ :=
  Gamma ((a : ℂ) + 1 / 2) / (Gamma (a : ℂ) * Gamma (1 / 2)) *
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((a : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
      (1 - z * t) ^ (-(a : ℂ))

/-- `τ = (1 + N√-3)/2`. -/
noncomputable def τ₃ (N : ℕ) : ℂ := (1 + N * (Real.sqrt 3 : ℂ) * I) / 2

/-- `τ = (1 + N√-1)/2`. -/
noncomputable def τ₁ (N : ℕ) : ℂ := (1 + N * I) / 2

/-- Case I: `α = (λ³ - √27 λ⁻³)² / (4√27)` with `λ = η((τ + 1)/3) / η(τ)`, `τ = τ₃ N`. -/
noncomputable def αI (N : ℕ) : ℂ :=
  let lam := ModularForm.eta ((τ₃ N + 1) / 3) / ModularForm.eta (τ₃ N)
  (lam ^ 3 - (Real.sqrt 27 : ℂ) * lam⁻¹ ^ 3) ^ 2 / (4 * (Real.sqrt 27 : ℂ))

/-- Case II: `α = (λ⁶ - √64 λ⁻⁶)² / (4√64)` with `λ = √2 η(2τ) / (ζ₄₈ η(τ))`,
`ζ₄₈ = e^(2πi/48)`, `τ = τ₁ N`. -/
noncomputable def αII (N : ℕ) : ℂ :=
  let lam := (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * τ₁ N) /
    (cexp (2 * π * I / 48) * ModularForm.eta (τ₁ N))
  (lam ^ 6 - (Real.sqrt 64 : ℂ) * lam⁻¹ ^ 6) ^ 2 / (4 * (Real.sqrt 64 : ℂ))

/-- The Eisenstein series `E₄(τ) = 1 + 240 ∑_{n ≥ 1} σ₃(n) qⁿ`, `q = e^(2πiτ)`. -/
noncomputable def E₄ (τ : ℂ) : ℂ :=
  1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * I * τ) ^ (n + 1)

/-- Klein's `j`-function, `j = E₄³ / η²⁴`. -/
noncomputable def jInv (τ : ℂ) : ℂ := E₄ τ ^ 3 / ModularForm.eta τ ^ 24

/-- The parameter must exist at each index. Infinitude counts values, not indices. -/
def familyClaim (a : ℝ) (generated : ℕ → ℂ → Prop) : Prop :=
  (∀ N : ℕ, 1 < N →
    (∃ α : ℂ, generated N α) ∧
    ∀ α : ℂ, generated N α →
      IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (F a (-α))) ∧
  {p : ℂ × ℂ | (∃ N : ℕ, 1 < N ∧ generated N p.1) ∧
    p.2 = F a (-p.1)}.Infinite

theorem main :
    familyClaim (1 / 3) (fun N α => α = αI N) ∧
    familyClaim (1 / 4) (fun N α => α = αII N) ∧
    familyClaim (1 / 6) (fun N α =>
      16 * 432 * α * (1 + α) = -jInv (τ₃ N) ∧ α.im = 0 ∧ 0 < α.re) := by
  sorry

end OMA.S_mo_258206_c2
