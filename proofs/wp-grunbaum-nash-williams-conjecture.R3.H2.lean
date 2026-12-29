import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R3
import Mathlib

-- Credit: @jmillertasirio
/-! Four-connectivity requires at least five vertices. -/

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R3.H2 := by
  intro V G _ _ _ empty connected
  have pos : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 5) connected.1
  exact (empty (Fintype.card_pos_iff.mp pos)).elim
