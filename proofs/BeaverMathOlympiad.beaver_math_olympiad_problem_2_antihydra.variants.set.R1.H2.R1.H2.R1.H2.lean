import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1_H2_R1

-- Credit: @SultanovIlnur
-- Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R1.H2.R1.H2.R1.H2: vacuous. Two hypotheses about the same term contradict each other.

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R1_H2_R1.H2 := by
  intro _ h1 h2
  exact absurd ((h1).trans_eq (h2)) (by decide)
