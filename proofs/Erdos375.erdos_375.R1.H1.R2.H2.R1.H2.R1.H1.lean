import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H2_R1_H2_R1

/-! The proposed interval is empty. -/
theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro p q _ upper lower
  omega
