import OMAReductions.R_Erdos951_erdos_951_R5
import Mathlib

-- Credit: @jmillertasirio
/-! Strict growth rules out repeated sequence values. -/

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R5.H2 := by
  intro a bad _ mono
  exact (bad mono.injective).elim
