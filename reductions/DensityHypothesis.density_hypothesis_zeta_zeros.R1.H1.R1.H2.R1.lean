import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1

/-!
Split H2 at z.re = 0.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → 0 < z.im → z.im < 1 / 2 →
    ((1 / 4 : ℂ) + z ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * z) ≠ 1

def H2 : Prop :=
  ∀ z : ℂ, 0 < z.re → 0 < z.im → z.im < 1 / 2 →
    ((1 / 4 : ℂ) + z ^ 2) * completedRiemannZeta₀ (1 / 2 + Complex.I * z) ≠ 1

theorem main : H1 → H2 → OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1.H2 := by
  intro h1 h2 z
  rcases le_or_gt z.re 0 with hle | hgt
  · exact h1 z hle
  · exact h2 z hgt

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1_H2_R1
