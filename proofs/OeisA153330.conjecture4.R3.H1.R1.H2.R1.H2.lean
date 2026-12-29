import OMAReductions.R_OeisA153330_conjecture4_R3_H1_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step OeisA153330.conjecture4.R3.H1.R1.H2.R1.H2: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R3_H1_R1_H2_R1.H2 := by
  intro _ a b
  exact absurd (a.trans b) (by decide)
