import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1

-- Step Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on Fintype.card V (lower 12, upper 10), so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
