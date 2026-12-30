import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1

-- Step CasasAlvero.casas_alvero_conjecture.R2.H2.R1.H1.R1.H1
-- A field of characteristic zero is infinite, contradicting Finite K.
-- Credit: @benfavre

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro K _ _ _ hfin
  exact False.elim (not_finite K)
