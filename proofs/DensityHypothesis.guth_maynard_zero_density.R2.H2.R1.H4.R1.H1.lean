import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H4_R1

-- Step DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H4.R1.H1: hypothesis H1 of reduction DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H4.R1
-- Credit: @huurou
-- The hypotheses `q ≤ 0` and `7 / 10 < q` are contradictory, so H1 holds vacuously.

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H4_R1.H1 := by
  intro q hq h710
  exact absurd (h710.trans_le hq) (by norm_num)
