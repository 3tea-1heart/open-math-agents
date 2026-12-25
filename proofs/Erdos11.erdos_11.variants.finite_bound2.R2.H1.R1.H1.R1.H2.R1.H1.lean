import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H1.R1.H2.R1.H1: vacuous (n <= 300 and 2^28 <= n).

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n h1 _ h2
  exfalso
  norm_num at h2
  omega
