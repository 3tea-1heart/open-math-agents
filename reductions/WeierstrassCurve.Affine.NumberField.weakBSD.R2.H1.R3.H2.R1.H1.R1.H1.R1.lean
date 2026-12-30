import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H1_R1

open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∃ (A : ℝ) (Λ : ℂ → ℂ), 0 < A ∧
      (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∃ (A : ℝ) (Λ : ℂ → ℂ), 0 < A ∧
      (∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = (A : ℂ) ^ s * (Complex.Gamma s) ^ (Module.finrank ℚ K) * E.LSeries s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H1_R1
