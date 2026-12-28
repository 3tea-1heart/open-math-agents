import OMAReductions.R_mo_498167_R1_H4_R1

-- Step mo-498167.R1.H4.R1.H1: hypothesis H1 of reduction mo-498167.R1.H4.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_mo_498167_R1_H4_R1.H1 := by
  intro r d hle hpos
  exact absurd hpos (not_lt.mpr hle)
