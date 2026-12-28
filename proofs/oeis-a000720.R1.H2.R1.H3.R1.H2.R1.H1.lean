import OMAReductions.R_oeis_a000720_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a000720.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000720.R1.H2.R1.H3.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on x (lower 3158, upper 600), so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
