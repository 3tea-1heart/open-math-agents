import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Disjoint bounds in the case of the interval above 2145716. -/

theorem OMA.solution : OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro u v small large
  omega
