import OMAReductions.R_Green28_green_28_R4
import Mathlib

-- Step Green28.green_28.R4.H2
-- Credit: @SultanovIlnur
-- The hypothesis says the type has no element, but the statement itself already gives one.

theorem OMA.solution : OMA.R_Green28_green_28_R4.H2 := by
  intro X _ h
  exact (h ⟨X⟩).elim
