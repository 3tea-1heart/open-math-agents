import OMAReductions.R_mse_3206134_R1_H1_R1_H2_R1

-- Step mse-3206134.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction mse-3206134.R1.H1.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on n (lower 300, upper 9), so the step holds vacuously.

theorem OMA.solution : OMA.R_mse_3206134_R1_H1_R1_H2_R1.H2 := by
  intro x0
  intros
  exfalso
  omega
