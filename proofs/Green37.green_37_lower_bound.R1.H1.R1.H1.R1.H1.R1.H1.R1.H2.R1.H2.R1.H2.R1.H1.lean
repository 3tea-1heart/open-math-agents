import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
