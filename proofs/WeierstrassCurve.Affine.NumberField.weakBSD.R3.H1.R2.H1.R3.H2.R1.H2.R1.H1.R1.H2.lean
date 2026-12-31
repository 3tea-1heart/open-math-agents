import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1_H1_R1

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- The hypotheses bound Module.finrank ℚ K from below by 2 and from above by 1, so the step holds vacuously.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro K
  intros
  exfalso
  omega
