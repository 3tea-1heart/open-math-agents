import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1_H2_R1

-- Step Erdos424.erdos_424.variants.exact_density.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos424.erdos_424.variants.exact_density.R1.H2.R1.H2.R1
-- Credit: @yidakra
-- The hypotheses ε ≤ 0 and 0 < ε contradict each other, so the step holds vacuously.

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1_H2_R1.H1 := by
  intro ε h1 h2
  exact absurd h2 (not_lt.2 h1)
