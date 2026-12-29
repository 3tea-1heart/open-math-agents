import OMAReductions.R_arxiv_2611_17706_R1

theorem OMA.solution : OMA.R_arxiv_2611_17706_R1.H1 := by
  intro p hp h2 hgt
  have := (Nat.Prime.even_iff hp.out).mp (Nat.even_iff.mpr h2)
  omega
