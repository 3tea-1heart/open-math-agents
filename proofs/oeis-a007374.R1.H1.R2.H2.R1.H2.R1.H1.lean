import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step oeis-a007374.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007374.R1.H1.R2.H2.R1.H2.R1
-- Credit: @yidakra
-- A positive x that 1806 ^ 2 divides is at least 3261636, but x ≤ 300: the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro x h1 h2 h3
  intros
  exfalso
  have h4 := Nat.le_of_dvd h1 h3
  norm_num at h4
  omega
