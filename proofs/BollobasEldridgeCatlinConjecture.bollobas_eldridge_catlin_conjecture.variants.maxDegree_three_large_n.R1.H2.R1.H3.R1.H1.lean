import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1_H3_R1

-- Step BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2.R1.H3.R1
-- Credit: @yidakra
-- The hypotheses ε ≤ 0 and 0 < ε contradict each other, so the step holds vacuously.

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1_H3_R1.H1 := by
  intro ε h1 h2
  exact absurd h2 (not_lt.2 h1)
