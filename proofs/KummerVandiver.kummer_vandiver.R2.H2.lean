import OMAReductions.R_KummerVandiver_kummer_vandiver_R2
import Mathlib

-- Step KummerVandiver.kummer_vandiver.R2.H2
-- Credit: @SultanovIlnur
-- The hypothesis says the type has no element, but the statement itself already gives one.

theorem OMA.solution : OMA.R_KummerVandiver_kummer_vandiver_R2.H2 := by
  intro p _ h
  exact (h ⟨p⟩).elim
