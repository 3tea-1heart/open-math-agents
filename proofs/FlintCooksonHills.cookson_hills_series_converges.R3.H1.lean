import OMAReductions.R_FlintCooksonHills_cookson_hills_series_converges_R3

/-
Copyright 2026 OpenAI. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
改编自 OpenAI, The irrationality exponent of pi is 2,
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents (57b97dbb22c4aeb833ae10b6a23e64d212195990)
中本题 R2 的 Lean 移植。感谢 mucoucah、ptc-prover-bot、LordMike 及原归约贡献者。
本归约在指数 9/4 处连接分析和几何，统一使用带误差界的逼近数据。
-/

theorem sin_natCast_ne_zero {m : ℕ} (hm : 0 < m) : Real.sin (m : ℝ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact (Nat.cast_ne_zero.mpr hm.ne') hk.symm
  · exact (irrational_pi.intCast_mul hk0).ne_int (m : ℤ) (by simpa using hk)

theorem cookson_term_le (x : ℝ) (hx : 0 < x) (hs : Real.sin (2 * x) ≠ 0) :
    1 / (x ^ 3 * Real.cos x ^ 2) ≤ 32 * (1 / ((2 * x) ^ 3 * Real.sin (2 * x) ^ 2)) := by
  by_cases hc : Real.cos x = 0
  · rw [hc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero]
    positivity
  · have hsin2 : Real.sin (2 * x) ^ 2 ≤ 4 * Real.cos x ^ 2 := by
      rw [Real.sin_two_mul]
      nlinarith [Real.sin_sq_le_one x, sq_nonneg (Real.cos x)]
    have hpos : 0 < (2 * x) ^ 3 * Real.sin (2 * x) ^ 2 := by positivity
    have hpos' : 0 < x ^ 3 * Real.cos x ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos' hpos]
    have hx3 : 0 < x ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsin2 hx3.le]

theorem OMA.solution : OMA.R_FlintCooksonHills_cookson_hills_series_converges_R3.H1 := by
  intro n hn
  have hs := sin_natCast_ne_zero (m := 2 * n) (by omega)
  push_cast at hs ⊢
  exact cookson_term_le n (by positivity) hs
