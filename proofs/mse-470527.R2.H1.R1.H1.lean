import OMAReductions.R_mse_470527_R2_H1_R1

/-
Copyright 2026 OpenAI. Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents 在 f69eacf417e77c42f18472fdb33070a247ef58db
的 FlintCooksonHills.flint_hills_series_converges.R2 所用的插值库和分析估计。
本题改用 11/4 次权重，按正切比较、整数间距和行列式估计重新分步。
-/
private theorem sine_weight (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0) :
    1 / (x ^ 2 * |y|) ≤
      1 / (x ^ (11 / 4 : ℝ) * y ^ 2) + 1 / x ^ (5 / 4 : ℝ) := by
  have he : (1 / (x ^ 2 * |y|)) ^ 2 =
      (1 / (x ^ (11 / 4 : ℝ) * y ^ 2)) * (1 / x ^ (5 / 4 : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, sq_abs, ← pow_mul, one_div_mul_one_div,
      mul_right_comm (x ^ (11 / 4 : ℝ)), ← Real.rpow_add hx]
    norm_num
  have h := sq_nonneg (1 / (x ^ (11 / 4 : ℝ) * y ^ 2) - 1 / x ^ (5 / 4 : ℝ))
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  nlinarith [show 0 ≤ (1 / (x ^ (11 / 4 : ℝ) * y ^ 2)) * (1 / x ^ (5 / 4 : ℝ)) by positivity]

theorem OMA.solution : OMA.R_mse_470527_R2_H1_R1.H1 := sine_weight
