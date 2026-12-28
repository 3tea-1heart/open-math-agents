import OMAReductions.R_oeis_a289194_R2_H1_R1
import Mathlib

-- Step oeis-a289194.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a289194.R2.H1.R1
-- Credit: @yidakra
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_oeis_a289194_R2_H1_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have h0 := hP.1
  omega
