import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R4_H2_R1

-- Step oeis-a177356.R1.H2.R2.H1.R4.H2.R1.H2: hypothesis H2 of reduction oeis-a177356.R1.H2.R2.H1.R4.H2.R1
-- Credit: @yidakra
-- The hypotheses bound b from below by 300 and from above by 256, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R4_H2_R1.H2 := by
  intro b
  intros
  exfalso
  omega
