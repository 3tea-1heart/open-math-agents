import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R1

-- Source: https://www.erdosproblems.com/114
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/022cbaa4881ecadb2934fee499cb9157609a5052/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R1.lean
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1.H2 := by
  intro n hlarge hsmall
  exact False.elim (by omega)
