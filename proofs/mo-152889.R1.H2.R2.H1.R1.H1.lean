import OMAReductions.R_mo_152889_R1_H2_R2_H1_R1

-- Credit: @SultanovIlnur
-- Step mo-152889.R1.H2.R2.H1.R1.H1: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_mo_152889_R1_H2_R2_H1_R1.H1 := by
  intro _ a b
  exact absurd (b.trans_le a) (by decide)
