import OMAReductions.R_Erdos873_erdos_873_R3_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The short initial segment already contradicts strict increase. -/

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R3_H2_R1.H1 := by
  intro a δ small _ pos mono
  have h : 1 < a 1 := lt_of_le_of_lt pos (mono (show (0 : ℕ) < 1 by decide))
  exact (not_lt_of_ge small h).elim
