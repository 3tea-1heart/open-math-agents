import OMAReductions.R_mo_491563_R1_H1_R2_H1_R1_H2_R1

-- Step mo-491563.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction mo-491563.R1.H1.R2.H1.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on n (lower 2187, upper 600), so the step holds vacuously.

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
