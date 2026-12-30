import OMAReductions.R_mse_470527_R2

/-
Copyright 2026 OpenAI. Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents 在 f69eacf417e77c42f18472fdb33070a247ef58db
的 FlintCooksonHills.flint_hills_series_converges.R2 所用的插值库和分析估计。
本题改用 11/4 次权重，按正切比较、整数间距和行列式估计重新分步。
-/
open OMA.R_mse_470527_R2

private theorem tan_bound (n : ℕ) (hn : 0 < n) :
    ‖Real.tan n / (n : ℝ) ^ 2‖ ≤
      8 * (1 / (((2*n : ℕ) : ℝ) ^ 2 * |Real.sin ((2*n : ℕ) : ℝ)|)) := by
  have hs := sin_nat_ne_zero (n := 2*n) (by omega)
  push_cast at hs ⊢
  rw [Real.sin_two_mul] at hs
  have hc : Real.cos n ≠ 0 := fun h => hs (by rw [h, mul_zero])
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hn', Real.tan_eq_sin_div_cos, abs_div]
  have hsin : |Real.sin n| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (n:ℝ), sq_nonneg (Real.cos n)]
  rw [Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs' : Real.sin n ≠ 0 := sin_nat_ne_zero hn
  have hsp := abs_pos.mpr hs'
  have hcp := abs_pos.mpr hc
  field_simp
  nlinarith

theorem OMA.solution : OMA.R_mse_470527_R2.H2 := tan_bound
