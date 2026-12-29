import OMAReductions.R_wpc_jacobi_bound_conjecture_R1_H2_R1

/-!
# Finite field of characteristic zero

A field of characteristic zero is infinite, so the hypothesis `Finite` is contradictory.
-/

theorem OMA.solution : OMA.R_wpc_jacobi_bound_conjecture_R1_H2_R1.H1 := by
  intro K _ _ δ n U P hfin
  have := hfin
  exact (not_finite K).elim
