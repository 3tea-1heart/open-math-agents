import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2_H3_R1

-- Credit: @SultanovIlnur
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2.R2.H3.R1.H1: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2_H3_R1.H1 := by
  intro _ a _ _ b
  exact absurd (b.trans_le a) (by decide)
