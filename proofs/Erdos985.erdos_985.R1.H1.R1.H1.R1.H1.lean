import OMAReductions.R_Erdos985_erdos_985_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos985_erdos_985_R1_H1_R1_H1_R1.H1 := by
  intro s hle hgt
  exact ((not_lt_of_ge hle) (lt_trans (by norm_num) hgt)).elim
