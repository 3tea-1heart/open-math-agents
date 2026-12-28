import OMAReductions.R_Erdos41_erdos_41_R5

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R5.H2 := by
  intro A _ hinf hne
  exact absurd hinf.nonempty hne
