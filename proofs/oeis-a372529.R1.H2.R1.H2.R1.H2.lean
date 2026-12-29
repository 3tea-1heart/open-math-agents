import OMAReductions.R_oeis_a372529_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The initial condition rules out the nonzero case. -/

theorem OMA.solution : OMA.R_oeis_a372529_R1_H2_R1_H2_R1.H2 := by
  intro a h h0
  exact (h h0).elim
