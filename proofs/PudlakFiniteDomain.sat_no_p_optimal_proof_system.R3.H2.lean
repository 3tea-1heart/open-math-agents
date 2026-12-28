import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3
import Mathlib

-- Step PudlakFiniteDomain.sat_no_p_optimal_proof_system.R3.H2
-- Credit: @SultanovIlnur
-- The hypothesis says the type has no element, but the statement itself already gives one.

theorem OMA.solution : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R3.H2 := by
  intro L _ h
  exact (h ⟨L⟩).elim
