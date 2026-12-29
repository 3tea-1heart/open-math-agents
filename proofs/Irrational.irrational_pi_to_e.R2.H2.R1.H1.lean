import OMAReductions.R_Irrational_irrational_pi_to_e_R2_H2_R1

-- Step Irrational.irrational_pi_to_e.R2.H2.R1.H1: hypothesis H1 of reduction Irrational.irrational_pi_to_e.R2.H2.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_Irrational_irrational_pi_to_e_R2_H2_R1.H1 := by
  intro q hq hlt _
  have h0 : (q : ℝ) ≤ 0 := by exact_mod_cast hq
  linarith
