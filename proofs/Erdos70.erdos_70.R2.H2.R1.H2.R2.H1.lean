import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1_H2_R2

-- Step Erdos70.erdos_70.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos70.erdos_70.R2.H2.R1.H2.R2
-- Credit: @Whiteoak789

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R2_H2_R1_H2_R2.H1 := by
  intro β n h4 _ _ _ hodd
  obtain ⟨k, hk⟩ := hodd
  omega
