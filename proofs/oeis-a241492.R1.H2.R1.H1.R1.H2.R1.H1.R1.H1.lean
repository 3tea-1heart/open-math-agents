import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241492.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on p (lower 1000, upper 300), so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
