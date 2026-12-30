import OMAReductions.R_wp_tate_conjecture_R1_H2_R1

/-!
# Proof of wp-tate-conjecture.R1.H2.R1.H1

Closes the empty branch where a field `K` of characteristic zero is assumed
finite (`CharZero` implies `Infinite`, contradicting `Finite K`).
-/

namespace OMA.P_wp_tate_conjecture_R1_H2_R1_H1

theorem main : OMA.R_wp_tate_conjecture_R1_H2_R1.H1 := by
  intro K _ _ _ _ _ _ _ _
  exact False.elim (not_finite K)

end OMA.P_wp_tate_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_tate_conjecture_R1_H2_R1.H1 :=
  OMA.P_wp_tate_conjecture_R1_H2_R1_H1.main
