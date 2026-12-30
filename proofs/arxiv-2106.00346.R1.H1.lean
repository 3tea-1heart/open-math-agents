import OMAReductions.R_arxiv_2106_00346_R1

theorem OMA.solution : OMA.R_arxiv_2106_00346_R1.H1 := by
  intro n h2 hp h3
  have := (Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr h2)
  omega
