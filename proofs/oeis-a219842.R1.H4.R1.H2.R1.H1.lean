import OMAReductions.R_oeis_a219842_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Tripling the upper bound is already enough to exclude this range. -/

theorem OMA.solution : OMA.R_oeis_a219842_R1_H4_R1_H2_R1.H1 := by
  intro k hu hl
  omega
