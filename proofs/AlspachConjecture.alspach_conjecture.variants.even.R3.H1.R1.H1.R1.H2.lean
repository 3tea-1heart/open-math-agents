import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H1_R1_H1_R1

-- Credit: @SultanovIlnur
-- Step AlspachConjecture.alspach_conjecture.variants.even.R3.H1.R1.H1.R1.H2: vacuous. The hypotheses bound one variable inconsistently.

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H1_R1_H1_R1.H2 := by
  intro _ a _ b
  exact absurd (a.trans_le b) (by decide)
