import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A250131
-- Credit: @eltociear (reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5de9b414ec7eb3fcaceef6bc217a8588bb79f72c/reductions/OeisA250131.conjecture_1.R1.H2.R1.H1.R1.lean
theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n p e hsmall hlarge
  exact False.elim (by omega)
