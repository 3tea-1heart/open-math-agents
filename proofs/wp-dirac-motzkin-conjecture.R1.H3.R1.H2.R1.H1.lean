import OMAReductions.R_wp_dirac_motzkin_conjecture_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro S small _ large
  exact (by decide : ¬ (26 : ℕ) ≤ 10) (large.trans small) |>.elim
