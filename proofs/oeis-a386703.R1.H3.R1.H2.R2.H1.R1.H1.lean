import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1

-- Source: https://oeis.org/A386703
-- Credit: @bcrowther86-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78dcfe91fd469b13743fa479027c5f877c2d7bf8/reductions/oeis-a386703.R1.H3.R1.H2.R2.H1.R1.lean
theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro n a m hsmall hlarge
  omega
