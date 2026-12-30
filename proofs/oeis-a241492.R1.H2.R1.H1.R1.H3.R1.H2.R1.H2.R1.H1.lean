import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @s618392

/-!
The two bounds on the first variable contradict each other, so the step holds vacuously.
-/

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p q h0 h1 h2
  omega
