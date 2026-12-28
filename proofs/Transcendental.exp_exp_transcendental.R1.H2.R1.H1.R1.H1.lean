import OMAReductions.R_Transcendental_exp_exp_transcendental_R1_H2_R1_H1_R1

/-!
For `m ≤ 0` and `q ≥ 4455977`, `q * exp (exp 1) > 0 ≥ m`.
-/

theorem OMA.solution : OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1_H1_R1.H1 := by
  intro m q hm hq
  have hpos : (0 : ℝ) < (q : ℝ) * Real.exp (Real.exp 1) :=
    mul_pos (by exact_mod_cast (show 0 < q by omega)) (Real.exp_pos _)
  have hle : (m : ℝ) ≤ 0 := by exact_mod_cast hm
  exact ne_of_gt (lt_of_le_of_lt hle hpos)
