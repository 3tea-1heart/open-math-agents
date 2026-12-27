import OMAReductions.R_oeis_a002383_R1_H1_R1_H3_R1

-- Source: https://oeis.org/A002383
-- Credit: @MMexicann (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5de9b414ec7eb3fcaceef6bc217a8588bb79f72c/reductions/oeis-a002383.R1.H1.R1.H3.R1.lean
theorem OMA.solution : OMA.R_oeis_a002383_R1_H1_R1_H3_R1.H1 := by
  intro p b c q r hsmall hp hlarge
  omega
