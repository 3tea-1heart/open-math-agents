import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H1_R1

-- Step OeisA233549.conjecture_2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA233549.conjecture_2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- The hypotheses bound n from below by 10000 and from above by 300, so the step holds vacuously.

theorem OMA.solution : OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n
  intros
  exfalso
  omega
