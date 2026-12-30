import OMAReductions.R_mo_209029_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The recurrence fixes a zero initial value. -/

theorem OMA.solution : OMA.R_mo_209029_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro a d hn h0
  contradiction
