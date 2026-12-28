import OMAReductions.R_oeis_a368133_R1_H1_R1_H1_R1
import Mathlib

-- Step oeis-a368133.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a368133.R1.H1.R1.H1.R1
-- Credit: @yidakra
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_oeis_a368133_R1_H1_R1_H1_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have h0 := hP.1
  omega
