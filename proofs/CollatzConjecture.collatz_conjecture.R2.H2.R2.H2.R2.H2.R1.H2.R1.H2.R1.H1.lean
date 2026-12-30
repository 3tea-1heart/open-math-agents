import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1
-- Credit: @Cube-Oakley
-- This branch assumes n % 2 = 0 and n % 2 ≠ 0, so it is empty.
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ h0 h1
  exfalso
  exact h1 h0
