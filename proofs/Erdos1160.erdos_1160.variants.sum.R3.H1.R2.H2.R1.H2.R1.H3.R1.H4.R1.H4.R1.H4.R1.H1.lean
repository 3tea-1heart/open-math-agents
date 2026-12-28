import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
/-! This branch requires a group of order at most 100 and at least 60000. -/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro S _ _ _ small _ _ _ large
  exact False.elim (by omega)
