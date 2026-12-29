import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2_H1_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro _ _ a _ _ b
  exact absurd (b.trans_le a) (by decide)
