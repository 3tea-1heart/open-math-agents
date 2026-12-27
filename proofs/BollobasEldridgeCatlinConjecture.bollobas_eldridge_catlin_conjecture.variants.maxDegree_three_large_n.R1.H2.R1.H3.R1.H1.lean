import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1_H3_R1

/-!
# Proof of BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2.R1.H3.R1.H1

Closes the empty lower branch `eps <= 0` and `0 < eps` by `linarith`.
-/

namespace OMA.P_Bollobas_maxDegree_three_R1_H2_R1_H3_R1_H1

theorem main : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1_H3_R1.H1 := by
  intro ε hle hgt
  linarith

end OMA.P_Bollobas_maxDegree_three_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Bollobas_maxDegree_three_R1_H2_R1_H3_R1_H1.main
