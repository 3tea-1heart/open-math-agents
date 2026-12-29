import OMAReductions.R_mo_320354_R1_H2_R1

-- Step mo-320354.R1.H2.R1.H1: hypothesis H1 of reduction mo-320354.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on x (lower 0, upper 0), so the step holds vacuously.

theorem OMA.solution : OMA.R_mo_320354_R1_H2_R1.H1 := by
  intro x0 h1 h2
  exfalso
  linarith
