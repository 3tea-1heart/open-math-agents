import OMAReductions.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! No first prime in this interval reaches the required lower bound. -/

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b _ hsmall hlarge
  have h : (600 : ℕ) < 70500000000000 ^ 2 := by norm_num
  exact (not_lt_of_ge hsmall (h.trans_le hlarge)).elim
