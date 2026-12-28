import OMAReductions.R_arxiv_2606_03627_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2606_03627_R1_H1_R1.H1 := by
  intro x hx hx'
  exact False.elim ((not_lt_of_ge hx) hx')

