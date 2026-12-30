import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1_H1_R1

open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → 3 ≤ Module.finrank ℚ K →
    ∃ (L : ℂ → ℂ) (ρ B : ℝ),
      HasseWeil.HasAnalyticContinuation E L ∧ 0 < ρ ∧ 0 ≤ B ∧
      ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖) ^ ρ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ (L : ℂ → ℂ) (ρ B : ℝ),
      HasseWeil.HasAnalyticContinuation E L ∧ 0 < ρ ∧ 0 ≤ B ∧
      ∀ s : ℂ, ‖L s‖ ≤ Real.exp (B * (1 + ‖s‖) ^ ρ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2_H2_R1_H1_R1
