import OMAReductions.R_oeis_a351497_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a351497.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a351497.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- The hypothesis 300 < c 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_oeis_a351497_R1_H2_R1_H2_R1.H2 := by
  intro c h hP
  intros
  exfalso
  have h0 := hP.1
  omega
