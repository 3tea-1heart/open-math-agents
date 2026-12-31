import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1.H1 := by
  intro η hle hpos
  exact False.elim ((lt_irrefl (0 : ℝ)) (lt_of_lt_of_le hpos hle))
