import OMAReductions.R_oeis_a373998_R1_H3_R1_H2_R1

-- Step oeis-a373998.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a373998.R1.H3.R1.H2.R1
-- Credit: @SultanovIlnur
-- The reduction file already proves this hypothesis as prime_powers; cite it.

theorem OMA.solution : OMA.R_oeis_a373998_R1_H3_R1_H2_R1.H1 :=
  OMA.R_oeis_a373998_R1_H3_R1_H2_R1.prime_powers
