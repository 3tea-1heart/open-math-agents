import Mathlib

/-!
# Asymptotic expansion of Jacobi function

Source: https://mathoverflow.net/questions/443831
Reference: L. Brandolini and G. Gigante, "Equiconvergence theorems for Chébli-Trimèche
hypergroups", Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 8(2) (2009), 211–265, Section 1.1
(pp. 219–220, Lemma 1.1 and Theorem 1.2).

For real `α > -1` and integer `β` with `α ± β > -1`, let
`A_{α,β}(t) = (sinh t)^{2α+1} (cosh t)^{2β+1}` and let `φ_λ^{α,β}` be the Jacobi function
(the unique even `C²` solution on `ℝ` of `L_{α,β} f = -(λ² + (α + β + 1)²) f` with
`f(0) = 1` and `f'(0) = 0`).

Does the Brandolini–Gigante Bessel-type asymptotic expansion (Theorem 1.2, pp. 219–220)
with holomorphic coefficients `a_m` (holomorphic on `{z ∈ ℂ | |Im z| < π/2}`, independent
of `λ`, with `a_0 = 2^α Γ(α + 1)`) and remainder `R_M(λ, t)` satisfying the same uniform
bounds on `R_M` and `∂R_M/∂t` extend to all `α > -1`, `β ∈ ℤ`, `α ± β > -1`?
-/

namespace OMA.S_mo_443831

/-- The Jacobi weight `A_{α,β}(t) = (sinh t)^{2α+1} (cosh t)^{2β+1}` for `t > 0`. -/
noncomputable def A (α β t : ℝ) : ℝ :=
  Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1)

/-- The Liouville perturbation potential `G_{α,β}(t)` from Brandolini–Gigante (0.6) for
`A_{α,β}(t) = (sinh t)^{2α+1} (cosh t)^{2β+1}`, extended continuously to `t = 0`:
`G_{α,β}(t) = (α² - 1/4) (1 / sinh² t - 1 / t²) - (β² - 1/4) / cosh² t`. -/
noncomputable def G (α β t : ℝ) : ℝ :=
  if t = 0 then
    -((α ^ 2 - 1 / 4) / 3) - (β ^ 2 - 1 / 4)
  else
    (α ^ 2 - 1 / 4) * (1 / Real.sinh t ^ 2 - 1 / t ^ 2) - (β ^ 2 - 1 / 4) / Real.cosh t ^ 2

/-- The Japanese-style bracket `⟨x⟩ = |x| / (1 + |x|)` from Brandolini–Gigante, p. 218. -/
noncomputable def bracket (x : ℝ) : ℝ :=
  |x| / (1 + |x|)

/-- The Bessel function of the first kind `J_ν(z)` of order `ν ∈ ℝ` on `ℂ` (principal branch). -/
noncomputable def besselJ (ν : ℝ) (z : ℂ) : ℂ :=
  (z / 2) ^ (ν : ℂ) *
    ∑' k : ℕ, (-1 : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((ν : ℂ) + k + 1)) *
      (z / 2) ^ (2 * k)

/-- The normalized Bessel function `𝒥_ν(z) = √z · J_ν(z)` (principal branch). -/
noncomputable def calJ (ν : ℝ) (z : ℂ) : ℂ :=
  z ^ ((1 / 2 : ℝ) : ℂ) * besselJ ν z

/-- Characterization of the Jacobi function `φ_λ^{α,β}` as the even `C²` solution of
`L_{α,β} φ = -(λ² + (α + β + 1)²) φ` on `(0, ∞)` with `φ(0) = 1` and `φ'(0) = 0`. -/
def IsJacobiFun (α β : ℝ) (lam : ℂ) (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧
  (∀ t : ℝ, φ (-t) = φ t) ∧
  φ 0 = 1 ∧
  deriv φ 0 = 0 ∧
  ∀ t : ℝ, 0 < t →
    deriv (deriv φ) t + ((deriv (A α β) t / A α β t : ℝ) : ℂ) * deriv φ t =
      -(lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2) * φ t

/-- The `M`-th remainder `R_M(λ, t)` in the Brandolini–Gigante expansion. -/
noncomputable def remainder (α β : ℝ) (a : ℕ → ℂ → ℂ) (M : ℕ) (lam : ℂ) (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt (A α β t) : ℝ) : ℂ) * φ t -
    ∑ m ∈ Finset.range (M + 1),
      a m (t : ℂ) * (calJ (α + (m : ℝ)) (lam * (t : ℂ)) / lam ^ ((m : ℂ) + (α : ℂ) + 1 / 2))

theorem main :
    ∀ (α : ℝ) (β : ℤ), -1 < α → -1 < α + (β : ℝ) → -1 < α - (β : ℝ) →
      ∃ a : ℕ → ℂ → ℂ,
        (∀ z : ℂ, a 0 z = ((2 ^ α * Real.Gamma (α + 1) : ℝ) : ℂ)) ∧
        (∀ m : ℕ, DifferentiableOn ℂ (a m) {z : ℂ | |z.im| < Real.pi / 2}) ∧
        (∀ lam : ℂ, lam ≠ 0 → ∃ φ : ℝ → ℂ, IsJacobiFun α (β : ℝ) lam φ) ∧
        (∀ M : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ (lam : ℂ) (φ : ℝ → ℂ), lam ≠ 0 → IsJacobiFun α (β : ℝ) lam φ →
            ∀ t : ℝ, 0 < t →
              let R := remainder α (β : ℝ) a M lam φ
              let Θ := Real.exp ((C / ‖lam‖) * ∫ v in (0 : ℝ)..t, |G α (β : ℝ) v|)
              let blt := bracket (‖lam‖ * t)
              let bt := bracket t
              if α ≠ 0 then
                ‖R t‖ ≤ C * (blt ^ (α + (M : ℝ) + 3 / 2) * bt ^ (M + 1) /
                    ‖lam‖ ^ (α + 3 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
                ‖deriv R t‖ ≤ C * (blt ^ (α + (M : ℝ) + 1 / 2) * bt ^ (M + 1) /
                    ‖lam‖ ^ (α + 1 / 2 + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ
              else
                ‖R t‖ ≤ C * (blt ^ ((M : ℝ) + 3 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
                    ‖lam‖ ^ ((3 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ ∧
                ‖deriv R t‖ ≤ C * (blt ^ ((M : ℝ) + 1 / 2) * bt ^ (M + 1) * Real.log (2 / blt) /
                    ‖lam‖ ^ ((1 / 2 : ℝ) + (M : ℝ))) * Real.exp (|lam.im| * t) * Θ) := by
  sorry

end OMA.S_mo_443831
