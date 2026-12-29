import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H3_R1

-- Step wp-cartan-hadamard-conjecture.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction wp-cartan-hadamard-conjecture.R1.H1.R1.H3.R1
-- Credit: @yidakra
-- The hypotheses bound n from below by 300 and from above by 4, so the step holds vacuously.

theorem OMA.solution : OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H3_R1.H2 := by
  intro n
  intros
  exfalso
  omega
