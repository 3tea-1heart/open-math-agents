import OMAReductions.R_EulerBrick_cuboidThree_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step EulerBrick.cuboidThree.R1.H2.R1.H1: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R1_H2_R1.H1 := by
  intro _ _ _ a _ b
  exact absurd (b.trans_le a) (by decide)
