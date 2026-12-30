import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Step Erdos1004.erdos_1004.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes d % 2 = 0 and d % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
