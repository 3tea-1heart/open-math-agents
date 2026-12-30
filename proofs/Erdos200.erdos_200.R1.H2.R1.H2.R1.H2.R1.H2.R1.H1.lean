import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Step Erdos200.erdos_200.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes C % 2 = 0 and C % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
