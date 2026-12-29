import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H2_R1

open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (A : ℝ) (Λ : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → 0 < A →
    (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) →
    (∀ s : ℂ, 3 / 2 < s.re →
      Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re < 3 / 2 →
      Λ (2 - s) = ε * Λ s

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (A : ℝ) (Λ : ℂ → ℂ), 2 < Module.finrank ℚ K → 0 < A →
    (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) →
    (∀ s : ℂ, 3 / 2 < s.re →
      Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re < 3 / 2 →
      Λ (2 - s) = ε * Λ s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ A Λ
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E A Λ h
  · exact h2 K E A Λ (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H2_R1
