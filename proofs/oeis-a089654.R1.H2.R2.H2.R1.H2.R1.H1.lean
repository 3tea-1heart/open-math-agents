import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a089654.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089654.R1.H2.R2.H2.R1.H2.R1
-- Credit: @yidakra
-- For n ≤ 319 the number 2 * n + 1 is at most 639, which is below 2^58 + 59: the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 h5 h6
  clear h1 h3 h4 h5
  omega
