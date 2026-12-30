import OMAReductions.R_arxiv_2601_10584_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2601_10584_R1_H2_R1.H2 := by
  intro f h1 _ _ hf0
  rw [hf0, norm_zero] at h1
  norm_num at h1
