import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The initial value rules out the specified range. -/

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1.H2 := by
  intro a hgt hzero
  rw [hzero] at hgt
  omega
