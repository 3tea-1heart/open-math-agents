import OMAReductions.R_oeis_a002048_R1_H1_R1_H2_R1

-- Step oeis-a002048.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002048.R1.H1.R1.H2.R1
-- Credit: @SultanovIlnur
-- The reduction file already proves this hypothesis as unbounded_set; cite it.

theorem OMA.solution : OMA.R_oeis_a002048_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a002048_R1_H1_R1_H2_R1.unbounded_set
