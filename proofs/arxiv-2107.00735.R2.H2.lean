import OMAReductions.R_arxiv_2107_00735_R2

theorem OMA.solution : OMA.R_arxiv_2107_00735_R2.H2 := by
  intro G _ _ hc
  exact absurd ⟨1⟩ hc
