import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1

/-!
Split H2 at q = 0.
-/

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 1 < q → (2 : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 1 < q → (2 : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

theorem main : H1 → H2 → OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1.H2 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H2_R1
