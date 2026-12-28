import OMAReductions.R_Erdos257_erdos_257_R3

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R3.H2 := by
  unfold OMA.R_Erdos257_erdos_257_R3.H2
  intro A h1 h2
  exact absurd (h2.nonempty) h1
