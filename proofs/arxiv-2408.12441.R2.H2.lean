import OMAReductions.R_arxiv_2408_12441_R2

theorem OMA.solution : OMA.R_arxiv_2408_12441_R2.H2 := by
  intro F _ _ _ _ _ hc
  exact absurd ⟨0⟩ hc
