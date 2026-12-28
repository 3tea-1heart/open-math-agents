import OMAReductions.R_oeis_a358354_R1_H2_R1

-- Step oeis-a358354.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a358354.R1.H2.R1
-- Credit: @yidakra
-- The hypotheses bound r 0 from below by 300 and from above by 1, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a358354_R1_H2_R1.H2 := by
  intro r
  intros
  exfalso
  omega
