import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @SultanovIlnur
-- Step oeis-a006093.R2.H2.R1.H1.R1.H2.R1.H3.R1.H1: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro _ a _ _ _ _ _ b
  exact absurd (b.trans a) (by decide)
