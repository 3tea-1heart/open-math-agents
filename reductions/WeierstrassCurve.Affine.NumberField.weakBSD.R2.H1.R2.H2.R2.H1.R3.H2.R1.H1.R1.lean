import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∃ (A : ℝ) (ε : ℂ) (F : ℂ → ℂ), 0 < A ∧ ‖ε‖ = 1 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, 3 ≤ s.re → F s = Gamma s * E.LSeries s) ∧
      (∀ s : ℂ, F s = ε * (A : ℂ) ^ (2 - 2 * s) * F (2 - s)) ∧
      ∃ M ≥ 0, ∃ D : ℝ, ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 3 →
        ‖F s‖ ≤ M * Real.exp (D * |s.im|)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R3_H2_R1_H1_R1
