import OMAReductions.R_Erdos562_erdos_562_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
