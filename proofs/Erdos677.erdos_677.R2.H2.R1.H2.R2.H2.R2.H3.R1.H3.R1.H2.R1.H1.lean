import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H2.R1.H1: the hypotheses m <= 300, 2^32 < n and n + k <= m are contradictory.

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H2_R1.H1
  intros
  omega
