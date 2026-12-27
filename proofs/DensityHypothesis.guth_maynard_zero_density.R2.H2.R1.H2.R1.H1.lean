import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H2_R1

-- Step DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ q : ℚ, q ≤ 0 → 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →     ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,       (Complex.zeroCountOn riemannZeta         {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧           (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤         C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ)

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H2_R1.H1 := by
  intro q hle hge
  linarith

