import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

-- Source: https://www.erdosproblems.com/677
-- Credit: @sntntHb
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5de9b414ec7eb3fcaceef6bc217a8588bb79f72c/reductions/Erdos677.erdos_677.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.lean
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro k m n hsmall hlarge
  exact False.elim (by omega)
