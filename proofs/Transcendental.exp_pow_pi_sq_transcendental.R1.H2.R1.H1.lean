import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H2_R1

/-! Vacuous case: no real number satisfies both a ≤ 0 and 1 < a. -/

theorem OMA.solution : OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H2_R1.H1 := by
  intro a hle hgt
  linarith
