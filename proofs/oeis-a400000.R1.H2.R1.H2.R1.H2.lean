import OMAReductions.R_oeis_a400000_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! There are no earlier sites at the origin. -/

theorem OMA.solution : OMA.R_oeis_a400000_R1_H2_R1_H2_R1.H2 := by
  intro a h ha
  have h0 : a 0 ≤ 0 := (ha 0).2 (by simp)
  omega
