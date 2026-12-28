import OMAReductions.R_wp_abundance_conjecture_R1_H2_R1

/-!
# Proof of wp-abundance-conjecture.R1.H2.R1.H1

Every characteristic-zero field `K` is infinite (`CharZero.infinite`), contradicting `Finite K`.
-/

theorem OMA.solution : OMA.R_wp_abundance_conjecture_R1_H2_R1.H1 := by
  intro K _ _ _ _ _ _ _ hfin
  exact False.elim (not_finite K)
