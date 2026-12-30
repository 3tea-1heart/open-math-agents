import OMAReductions.R_oeis_a257884_R1_H1_R1_H1_R1

-- Step oeis-a257884.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a257884.R1.H1.R1.H1.R1
-- Credit: @SultanovIlnur
-- The reduction file already proves this hypothesis as finite_defect; cite it.

theorem OMA.solution : OMA.R_oeis_a257884_R1_H1_R1_H1_R1.H1 :=
  OMA.R_oeis_a257884_R1_H1_R1_H1_R1.finite_defect
