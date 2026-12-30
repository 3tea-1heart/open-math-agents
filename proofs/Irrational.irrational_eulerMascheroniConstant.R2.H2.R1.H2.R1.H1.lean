import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1
-- Step Irrational.irrational_eulerMascheroniConstant.R2.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes M % 2 = 0 and M % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
