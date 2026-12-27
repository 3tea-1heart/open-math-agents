import OMAReductions.R_wp_quadrisecants_of_wild_knots_R2_H2_R1

/-!
# Proof of wp-quadrisecants-of-wild-knots.R2.H2.R1.H2

Closes the empty branch `0 < a` and `a < 0` by `linarith`.
-/

namespace OMA.P_wp_quadrisecants_of_wild_knots_R2_H2_R1_H2

theorem main : OMA.R_wp_quadrisecants_of_wild_knots_R2_H2_R1.H2 := by
  intro a _ hgt hlt
  linarith

end OMA.P_wp_quadrisecants_of_wild_knots_R2_H2_R1_H2

theorem OMA.solution : OMA.R_wp_quadrisecants_of_wild_knots_R2_H2_R1.H2 :=
  OMA.P_wp_quadrisecants_of_wild_knots_R2_H2_R1_H2.main
