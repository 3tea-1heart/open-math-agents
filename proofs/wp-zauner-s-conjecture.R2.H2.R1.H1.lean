import OMAReductions.R_wp_zauner_s_conjecture_R2_H2_R1
/-!
-- Source: https://github.com/marozols/SIC-existence (commit 91e3a43, Apache-2.0)
-- Credit: Maris Ozols; @laurilehtinen (Lean 4.33.1 port)
-/
theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R2_H2_R1.H1 := by
  exact @SIC.hasSum_mellinInv_nat_mul
