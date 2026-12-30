import OMAReductions.R_bondy_small_cycle_double_cover_R3
import Mathlib

-- Credit: @jmillertasirio
/-! Use the vertex lower bound in the empty case. -/

theorem OMA.solution : OMA.R_bondy_small_cycle_double_cover_R3.H2 := by
  intro V _ _ G empty h
  exact (empty (Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) h))).elim
