import OMAReductions.R_oeis_a006577_R2_H1_R1_H1_R1

-- Step oeis-a006577.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a006577.R2.H1.R1.H1.R1
-- Credit: @bobcy2015

theorem OMA.solution : OMA.R_oeis_a006577_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a006577_R2_H1_R1_H1_R1.H1
  intro n hn hlarge
  exfalso
  omega
