import OMAReductions.R_oeis_a372529_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a372529_R1_H2_R1_H1_R1.H2 := by
  intro a nonzero zero
  exact (nonzero zero).elim
