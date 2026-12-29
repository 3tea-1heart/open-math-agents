import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H3_R1

-- Step LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best.R1.H3.R1.H1
-- The hypotheses p.natDegree ≤ 3 and 42 ≤ p.natDegree are contradictory.
-- Credit: @benfavre

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R1_H3_R1.H1 := by
  intro p hle _ _ _ hge
  omega
