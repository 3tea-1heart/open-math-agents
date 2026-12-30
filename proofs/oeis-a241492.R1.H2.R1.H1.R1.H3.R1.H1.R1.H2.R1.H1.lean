import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
The inherited lower bound 23256 < p excludes the entire interval p ≤ 600.
-/

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro p q _ hi lo
  exfalso
  omega
