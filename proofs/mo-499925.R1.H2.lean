import OMAReductions.R_mo_499925_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Real-valued measurability forces an uncountable underlying set. -/

theorem OMA.solution : OMA.R_mo_499925_R1.H2 := by
  intro X _ _ empty _ h
  have size := h.1
  have eq : Cardinal.mk X = 0 := Cardinal.mk_eq_zero_iff.mpr (not_nonempty_iff.mp empty)
  rw [eq] at size
  exact (not_lt_of_ge bot_le size).elim
