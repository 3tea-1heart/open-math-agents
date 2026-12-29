import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1.H1
  intro n h1 _ h3
  exfalso
  rw [Nat.odd_iff] at h3
  omega
