import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hr htest
  have hm : m = 50163 := by omega
  subst m
  have h := htest 3 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
