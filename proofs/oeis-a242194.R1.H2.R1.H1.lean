import OMAReductions.R_oeis_a242194_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a242194_R1_H2_R1.H1 := by
  intro e hz ho
  exact (zero_ne_one (α := ℤ) (hz.symm.trans ho)).elim
