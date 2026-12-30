import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1
-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes n % 2 = 0 and n % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro _ _ h0 h1
  exfalso
  exact h1 h0
