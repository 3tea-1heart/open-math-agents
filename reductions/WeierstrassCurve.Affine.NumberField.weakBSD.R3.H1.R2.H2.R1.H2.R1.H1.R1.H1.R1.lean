import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ), Module.finrank ℚ K ≤ 2 → (E.j = 0 ∨ E.j = 1728) →
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ), 2 < Module.finrank ℚ K → (E.j = 0 ∨ E.j = 1728) →
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _ F G n
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E F G n h
  · exact h2 K E F G n (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
