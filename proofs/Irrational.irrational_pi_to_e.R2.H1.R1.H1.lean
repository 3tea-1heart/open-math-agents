import OMAReductions.R_Irrational_irrational_pi_to_e_R2_H1_R1

theorem OMA.solution : OMA.R_Irrational_irrational_pi_to_e_R2_H1_R1.H1 := by
  intro q hle hgt
  have hle' : (q : ℝ) ≤ 0 := by exact_mod_cast hle
  linarith
