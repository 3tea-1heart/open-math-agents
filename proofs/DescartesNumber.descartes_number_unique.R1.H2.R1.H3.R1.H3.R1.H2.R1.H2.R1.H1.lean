import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1
  intros
  exfalso
  first | omega | linarith
