import OMAReductions.R_mse_3587363_R2_H4_R1_H2_R1

-- Source: https://math.stackexchange.com/questions/3587363
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5de9b414ec7eb3fcaceef6bc217a8588bb79f72c/reductions/mse-3587363.R2.H4.R1.H2.R1.lean
theorem OMA.solution : OMA.R_mse_3587363_R2_H4_R1_H2_R1.H1 := by
  intro n p m e hsmall hlarge
  exact False.elim (by omega)
