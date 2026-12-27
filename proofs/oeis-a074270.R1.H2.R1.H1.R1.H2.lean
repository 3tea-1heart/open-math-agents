import OMAReductions.R_oeis_a074270_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A cubic cannot lie above the degree cutoff. -/

theorem OMA.solution : OMA.R_oeis_a074270_R1_H2_R1_H1_R1.H2 := by
  intro P hi _ he
  rw [he] at hi
  omega
