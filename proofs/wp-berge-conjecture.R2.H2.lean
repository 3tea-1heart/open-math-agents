import OMAReductions.R_wp_berge_conjecture_R2
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_wp_berge_conjecture_R2.H2 := by
  intro x h
  exact (h ⟨x⟩).elim
