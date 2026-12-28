import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3_H2_R1

open scoped Topology NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (c : ℂ), Module.finrank ℚ K ≤ 2 → c.re = 2 →
    ∀ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt E.LSeries p c →
    ∀ r : ℝ≥0, (r : ℝ) < 3 / 2 → ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ * (r : ℝ) ^ n ≤ C

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (c : ℂ), 2 < Module.finrank ℚ K → c.re = 2 →
    ∀ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt E.LSeries p c →
    ∀ r : ℝ≥0, (r : ℝ) < 3 / 2 → ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ * (r : ℝ) ^ n ≤ C

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3.H2 := by
  intro h1 h2 K _ _ _ E _ c
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E c h
  · exact h2 K E c (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R3_H2_R1
