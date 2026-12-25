import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1

-- Step SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1.R2.H3.R1.H1: vacuous (p <= 300 and 10^10 < p).

theorem OMA.solution : OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1.H1 := by
  intro p h1 _ h2
  exfalso
  norm_num at h2
  omega
