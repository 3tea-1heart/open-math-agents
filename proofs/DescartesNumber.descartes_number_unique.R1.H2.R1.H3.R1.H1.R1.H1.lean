import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fae8c01f53a7ca66a6b6a7ede15541a3e4ff15e/reductions/DescartesNumber.descartes_number_unique.R1.H2.R1.H3.R1.H1.R1.lean
-- Source: https://en.wikipedia.org/wiki/Descartes_number
theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m hm _ _ _ _ _ _ _ _ hbig
  omega
