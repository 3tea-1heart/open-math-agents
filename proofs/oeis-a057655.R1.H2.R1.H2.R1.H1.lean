import OMAReductions.R_oeis_a057655_R1_H2_R1_H2_R1

-- Step oeis-a057655.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a057655.R1.H2.R1.H2.R1
-- Credit: @SultanovIlnur
-- The reduction file already proves this hypothesis as by_distance; cite it.

theorem OMA.solution : OMA.R_oeis_a057655_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a057655_R1_H2_R1_H2_R1.by_distance
