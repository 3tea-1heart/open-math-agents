import OMAStatements.S_mo_279602

open OMA.S_mo_279602

lemma mo279602_norm_cpow (z : ℂ) (r : ℝ) (hz : ‖z‖ = 1) : ‖z ^ (r : ℂ)‖ = 1 := by
  have hn : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [Complex.cpow_def_of_ne_zero hn, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hz]

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    unfold S
    apply le_trans (norm_sum_le _ _)
    simp [mo279602_norm_cpow, hz]
  · simp [S]
