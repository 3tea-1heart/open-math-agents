import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Disjoint bounds in the case of the endpoints 50 and 65. -/

theorem OMA.solution : OMA.R_mo_388795_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u v small large
  omega
