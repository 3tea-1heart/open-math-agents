import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on Module.finrank ℚ K (lower 3, upper 2), so the step holds vacuously.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
