import OMAReductions.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos342.erdos_342.parts.i.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos342.erdos_342.parts.i.R1.H2.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_i_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have h0 := hP.1
  omega
