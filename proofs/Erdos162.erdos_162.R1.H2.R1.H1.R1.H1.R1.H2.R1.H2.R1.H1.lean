import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
-- Step Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes b % 2 = 0 and b % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
