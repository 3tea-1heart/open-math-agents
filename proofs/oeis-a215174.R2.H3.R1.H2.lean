import OMAReductions.R_oeis_a215174_R2_H3_R1
import Mathlib

-- Step oeis-a215174.R2.H3.R1.H2: hypothesis H2 of reduction oeis-a215174.R2.H3.R1
-- Credit: @yidakra
-- The step holds vacuously. R 0 counts a subset of range 1 x range 1, so R 0 is at most 1, against 300 < R 0.

theorem OMA.solution : OMA.R_oeis_a215174_R2_H3_R1.H2 := by
  intro R h hP
  intros
  exfalso
  rw [hP 0] at h
  have h1 := lt_of_lt_of_le h (Finset.card_filter_le _ _)
  simp at h1
