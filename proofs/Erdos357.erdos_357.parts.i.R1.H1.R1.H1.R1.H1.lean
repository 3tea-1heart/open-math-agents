import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H1_R1.H1
  intro x h1 h2
  exfalso
  have := Real.exp_pos 40
  linarith
