import OMAReductions.R_Erdos247_erdos_247_R2
import Mathlib

-- Credit: @jmillertasirio
/-! Two equal entries cannot occur in a strictly increasing exponent sequence. -/

theorem OMA.solution : OMA.R_Erdos247_erdos_247_R2.H2 := by
  intro n repeated increasing
  exact (repeated increasing.injective).elim
