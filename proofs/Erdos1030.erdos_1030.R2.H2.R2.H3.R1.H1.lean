import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos1030_erdos_1030_R2_H2_R2_H3_R1.H1
  intros
  exfalso
  first | omega | linarith
