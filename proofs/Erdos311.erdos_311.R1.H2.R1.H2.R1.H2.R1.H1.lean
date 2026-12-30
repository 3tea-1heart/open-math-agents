import OMAReductions.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
