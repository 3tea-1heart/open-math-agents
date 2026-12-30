import OMAReductions.R_Erdos667_erdos_667_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos667_erdos_667_R3_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
