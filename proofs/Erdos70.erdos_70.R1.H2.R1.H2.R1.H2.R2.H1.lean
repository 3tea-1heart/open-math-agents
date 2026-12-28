import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro β k h _ _ hk
  obtain ⟨r, hr⟩ := hk
  omega
