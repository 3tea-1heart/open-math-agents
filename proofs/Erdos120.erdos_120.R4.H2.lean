import OMAReductions.R_Erdos120_erdos_120_R4

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R4.H2 := by
  intro A hne hinf
  exact absurd hinf.nonempty hne
