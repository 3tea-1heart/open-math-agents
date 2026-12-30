import OMAReductions.R_oeis_a236243_R1_H2_R2_H1_R1
import Mathlib

-- Step oeis-a236243.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a236243.R1.H2.R2.H1.R1
-- Credit: @yidakra
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_oeis_a236243_R1_H2_R2_H1_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have h0 := hP.1
  omega
