import OMAReductions.R_NLSCritical_NLS_apriori_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean

/-! 分离非线性余项的梯度估计和自由传播子的线性估计。 -/
namespace OMA.R_NLSCritical_NLS_apriori_R2_H1_R1

open MeasureTheory Set
open scoped ENNReal

def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  ∃ δ₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ t₀ T : ℝ, -l ≤ t₀ → t₀ < T → T ≤ l →
      (∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10 ≤ δ₁) →
      ∀ j : Fin 3,
        ∫⁻ τ in Set.Icc t₀ T,
          (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => s.u τ x - U (τ - t₀) (s.u t₀) x) y
            (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) ≤
        ENNReal.ofReal (C₁ * (NLSCritical.energy (s.u t₀)) ^ 5 *
          (∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10) ^ 4)

def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  (∀ f : R3 → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
    ∫ x, ‖f x‖ ^ 10 ≤ (20 / 3 : ℝ) ^ 10 *
      (∑ j : Fin 3, (∫ x, ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ^ 10) ∧
  (∃ C_S > (0 : ℝ), ∀ ψ : SchwartzMap R3 ℂ,
    (∀ τ : ℝ, Integrable (fun x => ‖U τ ψ x‖ ^ 2) volume) ∧
    Integrable (fun τ : ℝ => ∫ x, ‖U τ ψ x‖ ^ 10) volume ∧
    ∫ τ : ℝ, ∫ x, ‖U τ ψ x‖ ^ 10 ≤
      C_S * (∑ j : Fin 3, ∫ x, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2) ^ 5)

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R2.H1 :=
  fun ha hb => ⟨ha, hb⟩

end OMA.R_NLSCritical_NLS_apriori_R2_H1_R1
