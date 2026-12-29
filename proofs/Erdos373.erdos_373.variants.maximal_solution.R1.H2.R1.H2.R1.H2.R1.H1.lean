import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred

-- Step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2.R1.H2.R1.H1: vacuous: two numeric hypotheses bound the same variable inconsistently.

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ a _ b
  exact absurd (b.trans a) (by decide)
