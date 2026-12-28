import OMAReductions.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @jmillertasirio
/-!
An odd parameter cannot be zero modulo four.
-/

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro M residue odd
  obtain ⟨k, hk⟩ := odd
  omega
