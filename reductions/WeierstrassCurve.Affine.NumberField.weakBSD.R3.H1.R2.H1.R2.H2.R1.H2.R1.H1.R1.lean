import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 2 →
    ∀ r : ℝ≥0, r < 1 → Summable fun m : ℕ =>
      ‖(∑ c : OrderedFinpartition m, (-1:ℂ)^c.length *
        LSeries (LSeries.logMul^[c.length] (fun n : ℕ => (E.LFunction n : ℂ))) 2 *
        ∏ j, (3:ℂ)*(c.partSize j).factorial) / m.factorial‖ * (r:ℝ)^m

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → Module.finrank ℚ K = 2 →
    ∀ r : ℝ≥0, r < 1 → Summable fun m : ℕ =>
      ‖(∑ c : OrderedFinpartition m, (-1:ℂ)^c.length *
        LSeries (LSeries.logMul^[c.length] (fun n : ℕ => (E.LFunction n : ℂ))) 2 *
        ∏ j, (3:ℂ)*(c.partSize j).factorial) / m.factorial‖ * (r:ℝ)^m

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H2_R1_H1_R1
