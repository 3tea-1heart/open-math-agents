import OMAReductions.R_arxiv_2103_05659_R1_H1_R1


theorem OMA.solution : OMA.R_arxiv_2103_05659_R1_H1_R1.H1 := by
  intro C₁ χ mv h0 hmv
  rw [h0, mul_zero]
  exact hmv
