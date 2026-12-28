import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Step DescartesNumber.descartes_number_unique.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1: vacuous: two numeric hypotheses bound the same variable inconsistently.

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro _ _ a _ _ _ _ _ _ _ _ b
  exact absurd (b.trans a) (by decide)
