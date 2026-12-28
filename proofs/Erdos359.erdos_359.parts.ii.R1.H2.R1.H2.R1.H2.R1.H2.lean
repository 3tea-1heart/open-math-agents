import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos359.erdos_359.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos359.erdos_359.parts.ii.R1.H2.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- The hypothesis 300 < A 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A h hP
  intros
  exfalso
  have h0 := hP.1
  omega
