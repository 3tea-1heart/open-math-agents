import OMAStatements.S_mo_223312

open MeasureTheory Filter OMA.S_mo_223312 in
theorem OMA.solution : type_of% @OMA.S_mo_223312.main := by
  refine
    have bt := ?bt
    have lim := ?lim
    ⟨bt, lim, fun Ω _ μ _ noise phase reference A hn hp hR hA htail => ?_⟩
  case bt =>
    intro A
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop two_ne_zero))
    have := ((he.const_sub 1).mul (((h.const_sub 1).sub ((h.pow 2).const_mul A)).pow 2)).sub
      ((h.pow 4).const_mul (Real.log 2))
    norm_num at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    unfold detectionBound
    field_simp
  case lim =>
    intro p q h0 h1
    have h := (((Real.hasDerivAt_binEntropy h0.ne' h1.ne).comp_of_eq 0
      ((hasDerivAt_mul_const (p - q)).const_add q) (by simp)).sub_const (Real.binEntropy q)).add
      (hasDerivAt_mul_const (Real.binEntropy q - Real.binEntropy p))
    convert h.tendsto_slope_zero_right using 2
    · simp [binaryMutualInformation, div_eq_inv_mul]
    · simp [binaryDivergence, Real.binEntropy]; ring
  refine
    have q := ?q
    have p2 := ?p2
    ⟨q, p2, fun ε hε => ?_⟩
  case q =>
    intro u hu hAt p q
    refine
      have l := ?l
      have ql := ?ql
      have qu := ?qu
      ⟨l, ql, qu, ?_⟩
    case l =>
      rw [← htail u hu.le, ← probReal_compl_eq_one_sub (measurableSet_le measurable_const hn.norm)]
      refine measureReal_mono fun w h => ?_
      have := norm_le_add_norm_add (u ^ 2 • phase w) (noise w)
      simp [hp] at h this ⊢
      linarith
    case ql | qu =>
      rw [← htail _ (by linarith)]
      refine measureReal_mono fun w h => ?_
      dsimp at h ⊢
      linarith [norm_add_le (reference w) (noise w), norm_le_add_norm_add' (reference w) (noise w), hR w]
    have h0 := (Real.exp_pos _).trans_le ql
    have h1 := lt_of_le_of_lt qu (Real.exp_lt_one_iff.2 (by nlinarith))
    refine ⟨h0, h1, ?_⟩
    have := (Real.log_le_log h0 qu).trans_eq (Real.log_exp _)
    unfold detectionBound binaryDivergence
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ p from measureReal_nonneg),
      mul_le_mul_of_nonneg_right l (sq_nonneg (u ^ 2 - u - A)),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (show p ≤ 1 from measureReal_le_one))
        (Real.log_nonpos (sub_nonneg.2 h1.le) (sub_le_self _ h0.le)),
      Real.binEntropy_le_log_two (p := p)]
  case p2 =>
    intro ε hε
    filter_upwards [eventually_ge_atTop (A + 2), (bt A).eventually_const_lt (sub_lt_self 1 hε)]
      with u h hD
    exact hD.trans_le (div_le_div_of_nonneg_right
      (q u (by linarith) (by nlinarith)).2.2.2.2.2 (by positivity))
  obtain ⟨u, h, hD⟩ := ((eventually_ge_atTop (A + 2)).and (p2 ε hε)).exists
  obtain ⟨-, -, -, h0, h1, -⟩ := q u (by linarith) (by nlinarith)
  refine ⟨u, by linarith, ?_⟩
  simpa only [div_div] using ((lim _ _ h0 h1).div_const (u ^ 4)).eventually_const_lt hD
