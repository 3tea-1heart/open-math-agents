import OMAReductions.R_wpc_omega_equals_two_R1_H1_R1

/-!
# Finite field of characteristic zero

A field of characteristic zero is infinite, so the hypothesis `Finite` is contradictory.
-/

theorem OMA.solution : OMA.R_wpc_omega_equals_two_R1_H1_R1.H1 := by
  intro F _ _ hfin
  have := hfin
  exact (not_finite F).elim
