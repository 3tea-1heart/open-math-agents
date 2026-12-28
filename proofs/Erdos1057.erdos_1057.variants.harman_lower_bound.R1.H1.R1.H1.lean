import OMAReductions.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The threshold appearing in the lower bound is strictly positive. -/

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_harman_lower_bound_R1_H1_R1.H1 := by
  intro β hβ h
  have hp : (0 : ℝ) < 15 / (32 * Real.sqrt (Real.exp 1)) := by positivity
  exact (not_lt_of_ge hβ (lt_trans hp h)).elim
