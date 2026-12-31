import OMAReductions.R_oeis_a155764_R1

open Real

private theorem lower155764 (m d : ℕ) (a s : ℝ)
    (ha : 1 ≤ a) (hs0 : 0 ≤ s) (hlog : a ≤ Real.log (m : ℝ))
    (hs : s ^ 2 ≤ a) (hb : (d : ℝ) < 0.138 * (a ^ 3 * s)) :
    (d : ℝ) < 0.138 * (Real.log (m : ℝ)) ^ (3.6 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hroot : s ≤ a ^ (1 / 2 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.rpow_nonneg ha0.le _)
    have h : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      norm_num
    rw [h]
    exact hs
  have hsplit : a ^ (7 / 2 : ℝ) = a ^ 3 * a ^ (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add ha0, Real.rpow_natCast]
  have h1 : a ^ 3 * s ≤ a ^ (7 / 2 : ℝ) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hroot (by positivity)
  have h2 : a ^ (7 / 2 : ℝ) ≤ a ^ (3.6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have h3 : a ^ (3.6 : ℝ) ≤ (Real.log (m : ℝ)) ^ (3.6 : ℝ) :=
    Real.rpow_le_rpow ha0.le hlog (by norm_num)
  linarith

private theorem log24_155764 : (3.17 : ℝ) ≤ Real.log (24 : ℝ) := by
  have h : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = (2 : ℝ) ^ 3 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [h]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private theorem log28_155764 : (3.32 : ℝ) ≤ Real.log (28 : ℝ) := by
  have h : Real.log (28 : ℝ) = 3 * Real.log 3 + Real.log (1 + (1 / 27 : ℝ)) := by
    rw [show (28 : ℝ) = (3 : ℝ) ^ 3 * (1 + (1 / 27 : ℝ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h' := Real.le_log_one_add_of_nonneg (x := (1 / 27 : ℝ)) (by norm_num)
  norm_num at h'
  rw [h]
  linarith [Real.log_three_gt_d9]

private theorem mono155764 (m : ℕ) (k a : ℝ) (hk : 0 < k)
    (hm : k ≤ (m : ℝ)) (h : a ≤ Real.log k) : a ≤ Real.log (m : ℝ) :=
  h.trans (Real.log_le_log hk hm)

theorem OMA.solution : OMA.R_oeis_a155764_R1.H2 := by
  unfold OMA.R_oeis_a155764_R1.H2
  intro m hm1 hm2
  interval_cases m
  · -- case 23
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    have hl : (1 : ℝ) ≤ Real.log (23 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lower155764 23 0 1 1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num)
  · -- case 24
    refine ⟨5, by norm_num, by norm_num, ?_⟩
    apply lower155764 24 5 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 24 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 25
    refine ⟨6, by norm_num, by norm_num, ?_⟩
    apply lower155764 25 6 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 25 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 26
    refine ⟨3, by norm_num, by norm_num, ?_⟩
    apply lower155764 26 3 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 26 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 27
    refine ⟨4, by norm_num, by norm_num, ?_⟩
    apply lower155764 27 4 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 27 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 28
    refine ⟨9, by norm_num, by norm_num, ?_⟩
    apply lower155764 28 9 3.32 1.82 (by norm_num) (by norm_num)
    · exact mono155764 28 28 3.32 (by norm_num) (by norm_num) log28_155764
    · norm_num
    · norm_num
  · -- case 29
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    apply lower155764 29 0 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 29 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 30
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    apply lower155764 30 1 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 30 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 31
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    apply lower155764 31 0 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 31 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 32
    refine ⟨9, by norm_num, by norm_num, ?_⟩
    apply lower155764 32 9 3.32 1.82 (by norm_num) (by norm_num)
    · exact mono155764 32 28 3.32 (by norm_num) (by norm_num) log28_155764
    · norm_num
    · norm_num
  · -- case 33
    refine ⟨4, by norm_num, by norm_num, ?_⟩
    apply lower155764 33 4 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 33 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 34
    refine ⟨3, by norm_num, by norm_num, ?_⟩
    apply lower155764 34 3 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 34 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 35
    refine ⟨6, by norm_num, by norm_num, ?_⟩
    apply lower155764 35 6 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 35 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 36
    refine ⟨5, by norm_num, by norm_num, ?_⟩
    apply lower155764 36 5 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 36 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 37
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    apply lower155764 37 0 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 37 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 38
    refine ⟨9, by norm_num, by norm_num, ?_⟩
    apply lower155764 38 9 3.32 1.82 (by norm_num) (by norm_num)
    · exact mono155764 38 28 3.32 (by norm_num) (by norm_num) log28_155764
    · norm_num
    · norm_num
  · -- case 39
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    apply lower155764 39 2 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 39 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 40
    refine ⟨3, by norm_num, by norm_num, ?_⟩
    apply lower155764 40 3 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 40 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 41
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    apply lower155764 41 0 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 41 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 42
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    apply lower155764 42 1 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 42 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 43
    refine ⟨0, by norm_num, by norm_num, ?_⟩
    apply lower155764 43 0 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 43 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 44
    refine ⟨3, by norm_num, by norm_num, ?_⟩
    apply lower155764 44 3 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 44 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
  · -- case 45
    refine ⟨2, by norm_num, by norm_num, ?_⟩
    apply lower155764 45 2 3.17 1.78 (by norm_num) (by norm_num)
    · exact mono155764 45 24 3.17 (by norm_num) (by norm_num) log24_155764
    · norm_num
    · norm_num
