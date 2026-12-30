import OMAReductions.R_oeis_a352057_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a352057.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a352057.R1.H2.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on u (lower 1000000, upper 300), so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a352057_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
