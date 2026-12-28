import OMAReductions.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1

-- Step every-real-k-below-random.R1.H3.R1.H2.R1.H2.R1.H1:
-- if x is compatible with a random real w, a common K-upper bound is random
-- and K-bounds x (Wang, Proposition 3.2(b)).

theorem OMA.solution :
    OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro U hU x hxunb hxnon hJ hc
  obtain ⟨w, hw, hcu⟩ := hc
  exact OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1.random_upper_bound_of_compatible_random
    hw hcu
