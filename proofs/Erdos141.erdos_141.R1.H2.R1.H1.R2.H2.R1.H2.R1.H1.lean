import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1
-- Step Erdos141.erdos_141.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes k % 2 = 0 and k % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro _ _ _ _ h0 h1
  exfalso
  exact h1 h0
