import OMAReductions.R_oeis_a361534_R2_H2_R1

-- Step oeis-a361534.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a361534.R2.H2.R1
-- Credit: @yidakra
-- The hypotheses bound a 0 from below by 300 and from above by 1, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a361534_R2_H2_R1.H2 := by
  intro a
  intros
  exfalso
  omega
