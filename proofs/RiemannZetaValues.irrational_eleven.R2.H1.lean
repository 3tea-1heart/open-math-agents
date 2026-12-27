import OMAReductions.R_RiemannZetaValues_irrational_eleven_R2

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R2.H1 := by
  unfold OMA.R_RiemannZetaValues_irrational_eleven_R2.H1
  rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : (1 : ℝ) < (11 : ℂ).re)]
  have hcast : (fun n : ℕ => 1 / (n : ℂ) ^ (11 : ℂ)) =
      fun n : ℕ => ((1 / (n : ℝ) ^ (11 : ℕ) : ℝ) : ℂ) := by
    ext n
    rw [show (11 : ℂ) = ((11 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_im]
