import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1_H2_R1_H1_R1.H2
  intros
  exfalso
  first | omega | (norm_num at * <;> omega)
