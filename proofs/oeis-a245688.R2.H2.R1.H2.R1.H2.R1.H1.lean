import OMAReductions.R_oeis_a245688_R2_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A245688
-- Credit: @trador01 (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78dcfe91fd469b13743fa479027c5f877c2d7bf8/reductions/oeis-a245688.R2.H2.R1.H2.R1.H2.R1.lean
theorem OMA.solution : OMA.R_oeis_a245688_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n j k hsmall hlarge
  omega
