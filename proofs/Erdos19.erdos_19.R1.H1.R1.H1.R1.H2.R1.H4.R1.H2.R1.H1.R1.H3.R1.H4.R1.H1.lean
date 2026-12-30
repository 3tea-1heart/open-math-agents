import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Step Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on L.card (lower 36, upper 10), so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
