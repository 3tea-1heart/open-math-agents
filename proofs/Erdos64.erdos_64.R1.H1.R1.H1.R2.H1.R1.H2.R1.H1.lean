import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The lower bound in this girth branch puts the graph outside the small-order range.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro V G _ _ small _ _ _ _ _ _ _ lower
  exact (absurd (lower.trans small) (by decide))
