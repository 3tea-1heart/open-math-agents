import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-! Erdős problem 64. The two cardinality bounds are incompatible. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro V G _ _ r h
  intros
  exfalso
  omega
