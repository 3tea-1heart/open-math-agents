import OMAReductions.R_mo_209029_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The initial value is fixed before the greedy recursion. -/

theorem OMA.solution : OMA.R_mo_209029_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a d h ha
  exact (h ha).elim
