import OMAReductions.R_opg_forcing_a_k_6_minor_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The order cutoff excludes all graphs in the parent range. -/

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R2_H1_R1_H1_R1.H1 := by
  intro V _ _ G _ small large
  exact False.elim (by omega)
