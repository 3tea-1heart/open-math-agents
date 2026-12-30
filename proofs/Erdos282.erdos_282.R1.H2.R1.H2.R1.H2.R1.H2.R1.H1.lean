import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Step Erdos282.erdos_282.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes a % 2 = 0 and a % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ _ h0 h1
  exfalso
  exact h1 h0
