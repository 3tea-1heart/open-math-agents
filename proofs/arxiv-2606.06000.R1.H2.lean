import OMAReductions.R_arxiv_2606_06000_R1

theorem OMA.solution : OMA.R_arxiv_2606_06000_R1.H2 := by
  intro G _ _ _ _ hc
  exact absurd ⟨1⟩ hc
