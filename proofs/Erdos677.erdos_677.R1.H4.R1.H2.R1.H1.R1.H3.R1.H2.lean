import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- Credit: @huurou

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2: vacuous: two numeric hypotheses bound the same variable inconsistently.

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro _ _ _ a _ b
  exact absurd (a.trans_le b) (by decide)
