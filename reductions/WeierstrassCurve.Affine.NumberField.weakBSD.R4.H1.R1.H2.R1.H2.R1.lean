import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → 3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → 3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H2_R1_H2_R1
