import OMAReductions.R_arxiv_2604_04505_R2

theorem OMA.solution : OMA.R_arxiv_2604_04505_R2.H2 := by
  intro K _ _ _ _ _ hc
  exact absurd ⟨0⟩ hc
