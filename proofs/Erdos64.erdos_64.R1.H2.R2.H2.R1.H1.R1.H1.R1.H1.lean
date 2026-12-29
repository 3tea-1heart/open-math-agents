import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The pentagon case for a distant pair has an explicit order threshold.
It is outside the range of the small-order reduction.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro W H _ _ small _ _ _ _ _ _ _ lower
  exact absurd (lower.trans small) (by decide)
