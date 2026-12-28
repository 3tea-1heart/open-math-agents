import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on Module.finrank ℚ K (lower 2, upper 1), so the step holds vacuously.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro x0
  intros
  exfalso
  omega
