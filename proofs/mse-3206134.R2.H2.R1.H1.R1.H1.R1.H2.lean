import OMAReductions.R_mse_3206134_R2_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_mse_3206134_R2_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mse_3206134_R2_H2_R1_H1_R1_H1_R1.H2
  intros
  exfalso
  first | omega | linarith
