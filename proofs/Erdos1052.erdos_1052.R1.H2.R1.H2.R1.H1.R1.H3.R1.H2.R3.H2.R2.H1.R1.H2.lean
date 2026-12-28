import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R2.H1.R1
-- Credit: @yidakra
-- The hypotheses bound t.val from below by 550110 and from above by 550110, so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2_H1_R1.H2 := by
  intro t
  intros
  exfalso
  omega
