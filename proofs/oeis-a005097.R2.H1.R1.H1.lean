import OMAReductions.R_oeis_a005097_R2_H1_R1

-- Step oeis-a005097.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a005097.R2.H1.R1
-- Credit: @yidakra
-- The hypotheses bound x from below by 450 and from above by 300, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a005097_R2_H1_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
