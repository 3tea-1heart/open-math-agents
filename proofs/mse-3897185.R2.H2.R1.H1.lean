import OMAReductions.R_mse_3897185_R2_H2_R1

-- Step mse-3897185.R2.H2.R1.H1: hypothesis H1 of reduction mse-3897185.R2.H2.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_mse_3897185_R2_H2_R1.H1 := by
  intro n _ _ hprime _ hn
  subst hn
  exact absurd (by norm_num) hprime
