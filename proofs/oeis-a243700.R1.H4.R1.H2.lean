import OMAReductions.R_oeis_a243700_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The defining condition fixes the first entry. -/

theorem OMA.solution : OMA.R_oeis_a243700_R1_H4_R1.H2 := by
  intro a h ha
  have h0 : a 0 = 0 := ha.1.1
  rw [h0] at h
  omega
