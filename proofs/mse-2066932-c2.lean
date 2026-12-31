import OMAStatements.S_mse_2066932_c2

open OMA.S_mse_2066932_c2

namespace OMA.P_mse_2066932_c2

open ModularForm UpperHalfPlane Set Filter
open scoped Topology MatrixGroups

lemma j_at_I : jC UpperHalfPlane.I = (1728 : ℂ) ^ 2 := by
  have hfix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-Complex.I)⁻¹ = Complex.I
    simp [Complex.inv_I]
  have hg : (↑ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' E₆ hg UpperHalfPlane.I
  change E₆ (ModularGroup.S • UpperHalfPlane.I) =
    UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I ^ (6 : ℤ) * E₆ UpperHalfPlane.I at h
  rw [hfix, ModularGroup.denom_S, UpperHalfPlane.coe_I] at h
  have hi : Complex.I ^ (6 : ℤ) = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, zpow_mul]
    norm_num [Complex.I_sq]
  rw [hi, neg_one_mul] at h
  have hz : E₆ UpperHalfPlane.I = 0 := by linear_combination h / 2
  have hd := discriminant_eq_E₄_cube_sub_E₆_sq UpperHalfPlane.I
  rw [hz] at hd
  have he : E₄ UpperHalfPlane.I ^ 3 = 1728 * ModularForm.discriminant UpperHalfPlane.I := by
    linear_combination -1728 * hd
  simp [jC, he, ← mul_assoc, discriminant_ne_zero, pow_two]

set_option maxHeartbeats 800000 in
lemma large_j : ∃ N : ℝ, 1 < N ∧ N < 101 / 100 ∧ 1000000 < (jIm N).re := by
  let p (y : ℝ) : ℍ := pt (max y (1 / 2)) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hp : Continuous p := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun y : ℝ => ((max y (1 / 2) : ℝ) : ℂ) * Complex.I)
    fun_prop
  have hj : Continuous jC := by
    exact (continuous_const.mul ((ModularFormClass.continuous E₄).pow 3)).div
      (ModularFormClass.continuous CuspForm.discriminant) discriminant_ne_zero
  have hp1 : p 1 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    norm_num [p, pt]
  have hh : {y : ℝ | 1000000 < (jC (p y)).re} ∈ 𝓝 (1 : ℝ) := by
    apply ((Complex.continuous_re.comp (hj.comp hp)).continuousAt).preimage_mem_nhds
    apply Ioi_mem_nhds
    change 1000000 < (jC (p 1)).re
    rw [hp1, j_at_I]
    norm_num [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  obtain ⟨N, hN, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (nhdsWithin_le_nhds (inter_mem hh (Iio_mem_nhds (show (1 : ℝ) < 101 / 100 by norm_num))))
  change 1 < N at hN
  have h := hs ⟨hN, le_rfl⟩
  change 1000000 < (jC (p N)).re ∧ N < 101 / 100 at h
  refine ⟨N, hN, h.2, ?_⟩
  have hpos : 0 < N := by linarith
  have hpt : p N = pt N hpos := by
    apply UpperHalfPlane.ext
    change ((max N (1 / 2) : ℝ) : ℂ) * Complex.I = (N : ℂ) * Complex.I
    rw [max_eq_left (show 1 / 2 ≤ N by linarith)]
  rw [jIm, dif_pos hpos, ← hpt]
  exact h.1

lemma K_lower {k : ℝ} (hk : 0 < k) (hk' : k < 1) : Real.pi / 2 ≤ K k := by
  have h (x : ℝ) : 0 < 1 - k ^ 2 * Real.sin x ^ 2 := by
    have hs : Real.sin x ^ 2 ≤ 1 := by
      have hs : |Real.sin x| ≤ |(1 : ℝ)| := by simpa using Real.abs_sin_le_one x
      simpa using sq_le_sq.mpr hs
    have hm : k ^ 2 * Real.sin x ^ 2 ≤ k ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hs (sq_nonneg k)
    nlinarith
  have hc : Continuous (fun x : ℝ => 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)) :=
    continuous_const.div (by fun_prop) fun x => ne_of_gt (Real.sqrt_pos.2 (h x))
  have hi := intervalIntegral.integral_mono_on (show 0 ≤ Real.pi / 2 by positivity)
    (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
      MeasureTheory.volume 0 (Real.pi / 2)) (hc.intervalIntegrable _ _) ?_
  · simpa [K] using hi
  intro x _
  apply (le_div_iff₀ (Real.sqrt_pos.2 (h x))).2
  have hm : 1 - k ^ 2 * Real.sin x ^ 2 ≤ 1 := sub_le_self _ (by positivity)
  simpa using Real.sqrt_le_sqrt hm

lemma poch_le (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    gcongr
    exact (ascPochhammer_pos n b (ha.trans_le hab)).le

lemma rhs_upper {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 1000) :
    ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 w ≤ 1000 / 999 := by
  let f (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (5 / 6) 1 n * w ^ n
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f, ordinaryHypergeometricCoefficient]
    have := ascPochhammer_pos n (1 / 6 : ℝ) (by norm_num)
    have := ascPochhammer_pos n (5 / 6 : ℝ) (by norm_num)
    have := ascPochhammer_pos n (1 : ℝ) (by norm_num)
    positivity
  have hle (n : ℕ) : f n ≤ (1 / 1000 : ℝ) ^ n := by
    have hp (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
        (ascPochhammer ℝ n).eval a ≤ (n.factorial : ℝ) := by
      simpa using poch_le n ha ha'
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      f n ≤ ((n.factorial : ℝ)⁻¹ * n.factorial * n.factorial *
          (n.factorial : ℝ)⁻¹) * (1 / 1000 : ℝ) ^ n := by
        simp only [f, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
        have := ascPochhammer_pos n (1 / 6 : ℝ) (by norm_num)
        have := ascPochhammer_pos n (5 / 6 : ℝ) (by norm_num)
        gcongr
        · exact hp _ (by norm_num) (by norm_num)
        · exact hp _ (by norm_num) (by norm_num)
      _ = _ := by field_simp
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]
  change (∑' n, f n) ≤ 1000 / 999
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by norm_num : (1 : ℝ) / 1000 < 1)
  have ht := (Summable.of_nonneg_of_le hf hle hg).tsum_le_tsum hle hg
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  norm_num at ht ⊢
  exact ht

lemma lhs_lower {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 1000) : 11 / 10 < lhs4 w := by
  let z := (1 - 2 * w) ^ 2
  have hz : 99 / 100 ≤ z := by dsimp [z]; nlinarith
  have hz' : z < 1 := by dsimp [z]; nlinarith [mul_pos hw (show 0 < 1 - w by linarith)]
  let f (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient (1 / 12 : ℝ) (5 / 12) (1 / 2) n * z ^ n
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f, ordinaryHypergeometricCoefficient]
    have := ascPochhammer_pos n (1 / 12 : ℝ) (by norm_num)
    have := ascPochhammer_pos n (5 / 12 : ℝ) (by norm_num)
    have := ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)
    positivity
  have hr : (ordinaryHypergeometricSeries ℝ (1 / 12 : ℝ) (5 / 12) (1 / 2)).radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith, by linarith⟩
  have hb : z ∈ Metric.eball (0 : ℝ)
      (ordinaryHypergeometricSeries ℝ (1 / 12 : ℝ) (5 / 12) (1 / 2)).radius := by
    have hnorm : ‖z‖ < 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ z by linarith)] using hz'
    rw [hr, mem_eball_zero_iff, ← ENNReal.coe_one, enorm_lt_coe]
    exact NNReal.coe_lt_coe.mp (show (↑‖z‖₊ : ℝ) < ↑(1 : NNReal) from hnorm)
  have hs : Summable f := by
    simpa only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] using
      (ordinaryHypergeometricSeries ℝ (1 / 12 : ℝ) (5 / 12) (1 / 2)).summable hb
  have ht := hs.sum_le_tsum (Finset.range 3) (fun n _ => hf n)
  have hz2 : (99 / 100 : ℝ) ^ 2 ≤ z ^ 2 := by gcongr
  simp only [lhs4, ordinaryHypergeometric_eq_tsum, smul_eq_mul]
  change 11 / 10 < ∑' n, f n
  refine lt_of_lt_of_le ?_ ht
  have htwo (a : ℝ) : (ascPochhammer ℝ 2).eval a = a * (a + 1) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_one]
    simp
  norm_num [f, ordinaryHypergeometricCoefficient, Finset.sum_range_succ, ascPochhammer_zero,
    ascPochhammer_one, htwo, Nat.factorial_succ, Nat.factorial_zero]
  nlinarith

end OMA.P_mse_2066932_c2

open OMA.P_mse_2066932_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2066932_c2.main) := by
  intro h
  obtain ⟨N, hN, hN', hj⟩ := large_j
  obtain ⟨⟨w, hw, hw', he⟩, hall⟩ := h.2.2.2.2.2.2.2.1 N hN
  have hval := congrArg Complex.re he
  change (12 ^ 3 / (4 * w * (1 - w)) : ℝ) = (jIm N).re at hval
  have hd : 0 < 4 * w * (1 - w) := mul_pos (by positivity) (by linarith)
  rw [← hval, lt_div_iff₀ hd] at hj
  have hhalf : 2 * w ≤ 4 * w * (1 - w) := by
    nlinarith [mul_nonneg hw.le (show 0 ≤ 1 / 2 - w by linarith)]
  have hwsmall : w < 1 / 1000 := by linarith
  obtain ⟨k, hk⟩ := h.2.2.2.2.2.2.1
  have hEq := (hall w ⟨hw, hw', he⟩).2.1 k hk
  have hK := K_lower hk.1 hk.2.1
  have hKp : 0 < K k := lt_of_lt_of_le (by positivity) hK
  have hroot : 37 / 20 < (12 : ℝ) ^ (1 / 4 : ℝ) := by
    have hp : ((12 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 12 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    by_contra! hle
    have : ((12 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (37 / 20 : ℝ) ^ (4 : ℕ) := by gcongr
    rw [hp] at this
    norm_num at this
  have hrp : 0 < (12 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hupper := rhs_upper hw hwsmall
  have hlower := lhs_lower hw hwsmall
  have hmul : lhs4 w * ((12 : ℝ) ^ (1 / 4 : ℝ) * K k) =
      (N + 1) / 2 * Real.pi * ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 w := by
    rw [hEq]
    field_simp
  have hleft : (11 / 10 : ℝ) * (37 / 20 * (Real.pi / 2)) ≤
      lhs4 w * ((12 : ℝ) ^ (1 / 4 : ℝ) * K k) := by gcongr
  have hright : (N + 1) / 2 * Real.pi * ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 w ≤
      (201 / 200 : ℝ) * Real.pi * (1000 / 999) := by
    calc
      _ ≤ (N + 1) / 2 * Real.pi * (1000 / 999) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) (by norm_num)
  linarith [Real.pi_pos]
