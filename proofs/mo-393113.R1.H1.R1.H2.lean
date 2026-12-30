import OMAReductions.R_mo_393113_R1_H1_R1
import Mathlib

-- Step mo-393113.R1.H1.R1.H2: hypothesis H2 of reduction mo-393113.R1.H1.R1
-- Credit: @yidakra
-- The step holds vacuously. Every term of a Kolakoski sequence is 1 or 2, against 300 < s 0.

theorem OMA.solution : OMA.R_mo_393113_R1_H1_R1.H2 := by
  intro s h hP
  intros
  exfalso
  have h0 := hP.1 0
  omega
