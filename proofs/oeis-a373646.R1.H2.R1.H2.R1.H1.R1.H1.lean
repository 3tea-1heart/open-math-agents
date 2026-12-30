import OMAReductions.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A373646
-- Credit: @niclorus
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78dcfe91fd469b13743fa479027c5f877c2d7bf8/reductions/oeis-a373646.R1.H2.R1.H2.R1.H1.R1.lean
theorem OMA.solution : OMA.R_oeis_a373646_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n e x q p u hsmall hlarge
  omega
