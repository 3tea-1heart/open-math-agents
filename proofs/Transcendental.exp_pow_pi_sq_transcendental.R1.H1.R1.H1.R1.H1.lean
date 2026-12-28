import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H1_R1

-- Credit: @El-Mallakh (parent reduction).
-- Source: https://en.wikipedia.org/wiki/Transcendental_number

theorem OMA.solution : OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H1_R1.H1 := by
  intro q hq hq1
  exfalso
  linarith
