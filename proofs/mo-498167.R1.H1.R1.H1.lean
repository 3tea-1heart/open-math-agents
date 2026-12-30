import OMAReductions.R_mo_498167_R1_H1_R1

-- Step mo-498167.R1.H1.R1.H1: hypothesis H1 of reduction mo-498167.R1.H1.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_mo_498167_R1_H1_R1.H1 := by
  intro r s hle hpos
  exact absurd hpos (not_lt.mpr hle)
