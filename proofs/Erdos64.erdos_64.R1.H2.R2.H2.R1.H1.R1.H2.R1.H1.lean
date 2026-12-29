import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Without a pentagon, the distant-pair branch includes the lower bound
of 26 on the order. That excludes this reduction's small range.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro W H _ _ small _ _ _ _ _ _ _ lower
  exact absurd (lower.trans small) (by decide)
