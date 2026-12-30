import OMAReductions.R_Green7_green_7_variants_positive_density_R1_H2_R1
import Mathlib

-- Step Green7.green_7.variants.positive_density.R1.H2.R1.H2: hypothesis H2 of reduction Green7.green_7.variants.positive_density.R1.H2.R1
-- Credit: @yidakra
-- The hypothesis 300 < a 0 contradicts the predicate: the sequence predicate fixes the value at index 0.

theorem OMA.solution : OMA.R_Green7_green_7_variants_positive_density_R1_H2_R1.H2 := by
  intro a h hP
  intros
  exfalso
  have h0 := hP.1
  omega
