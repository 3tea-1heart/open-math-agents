import OMAReductions.R_oeis_a000166_R1_H3_R2_H1_R1

-- Source: https://oeis.org/A000166
-- Credit: @dk8827 (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78dcfe91fd469b13743fa479027c5f877c2d7bf8/reductions/oeis-a000166.R1.H3.R2.H1.R1.lean
theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R2_H1_R1.H1 := by
  intro n a k hsmall hlarge
  omega
