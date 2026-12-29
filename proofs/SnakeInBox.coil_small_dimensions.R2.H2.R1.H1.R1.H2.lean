import OMAReductions.R_SnakeInBox_coil_small_dimensions_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_coil_small_dimensions_R2_H2_R1_H1_R1.H2
  intros
  exfalso
  first | omega | linarith
