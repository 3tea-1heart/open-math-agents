import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2

/-!
Split H2 at q = 0.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 7/10 < q → q < 23/30 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ (2:ℝ)^k < z.im ∧ z.im ≤ (2:ℝ)^(k+1)} : ℝ)
      ≤ C * ((2:ℝ)^k)^(15*(1-(q:ℝ))/(5*(q:ℝ)+3)+δ)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 7/10 < q → q < 23/30 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ (2:ℝ)^k < z.im ∧ z.im ≤ (2:ℝ)^(k+1)} : ℝ)
      ≤ C * ((2:ℝ)^k)^(15*(1-(q:ℝ))/(5*(q:ℝ)+3)+δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2.H2 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H2_R1
