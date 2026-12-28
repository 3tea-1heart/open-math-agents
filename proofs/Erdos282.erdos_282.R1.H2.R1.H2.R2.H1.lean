import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @jmillertasirio
/-! The residue-zero branch is incompatible with the odd numerator. -/

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R2.H1 := by
  intro a b hmod _ _ _ _ ha
  obtain ⟨j,hj⟩ := ha
  omega
