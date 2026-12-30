import OMAReductions.R_oeis_a085108_R1_H1_R1

-- Step oeis-a085108.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a085108.R1.H1.R1
-- Credit: @yidakra
-- The hypotheses bound d from below by 300 and from above by 2, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a085108_R1_H1_R1.H2 := by
  intro x0
  intros
  exfalso
  omega
