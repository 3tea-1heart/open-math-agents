import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A233549
-- Credit: @eltociear (reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5de9b414ec7eb3fcaceef6bc217a8588bb79f72c/reductions/OeisA233549.conjecture_2.R1.H2.R1.H2.R1.H2.R1.lean
theorem OMA.solution : OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p r q s hsmall hlarge
  exact False.elim (by omega)
