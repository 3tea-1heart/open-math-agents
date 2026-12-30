import OMAReductions.R_Erdos554_erdos_554_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos554_erdos_554_R2_H2_R1_H2_R1.H1
  intro n h1 h2
  exact (h2 h1).elim
