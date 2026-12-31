import OMAStatements.S_mo_195091

-- mass: Gaussian integral. q: completing the square turns the convolution into one kernel times a shifted kernel.
-- H: derivative in one coordinate. S: heat equation.
open OMA.S_mo_195091 Filter Real Function MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_195091.main := by
  have mass {t : ℝ} (h : 0 < t) : ∫ y, heatK1 t y = 1 := by
    simp_rw [heatK1, integral_const_mul, neg_div, div_eq_inv_mul (_ ^ 2), ← neg_mul]
    rw [integral_gaussian, sqrt_eq_rpow, show π / (4 * t)⁻¹ = 4 * π * t by field_simp, ← rpow_add (by positivity)]
    norm_num
  have H {n t} (y : Fin n → ℝ) j s : HasDerivAt (fun s ↦ heatK n t (update y j s)) (heatK n t (update y j s) * (-s / (2 * t))) s := by
    have : HasDerivAt (fun s ↦ normSq n (update y j s)) (2 * s) s := by
      refine (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1 (hasDerivAt_update y j s) i).pow 2).congr_deriv ?_
      simp [Pi.single_apply]
    refine ((this.neg.div_const (4 * t)).exp.const_mul _).congr_deriv ?_
    simp only [heatK, Pi.neg_apply]
    ring
  have S {n t} (x : Fin n → ℝ) (h : 0 < t) : HasDerivAt (fun s ↦ heatK n s x) (lap n (heatK n t) x) t := by
    have q j : pDeriv n j (heatK n t) = fun y ↦ heatK n t y * (-y j / (2 * t)) := funext fun y ↦ by
      simpa [pDeriv] using (H (t := t) y j (y j)).deriv
    have r j : pDeriv n j (pDeriv n j (heatK n t)) x = heatK n t x * (x j ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
      rw [q]
      simp only [pDeriv, update_self]
      refine ((H x j _).mul ((hasDerivAt_id _).neg.div_const _)).deriv.trans ?_
      simp
      ring
    simp_rw [lap, r, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
    refine ((((hasDerivAt_id t).const_mul (4 * π)).rpow_const (.inl (by simp; positivity))).mul ((hasDerivAt_const t _).div ((hasDerivAt_id t).const_mul 4) (by simp; positivity)).exp).congr_deriv ?_
    simp [heatK, normSq, rpow_sub_one (by positivity : 4 * π * t ≠ 0)]
    field_simp
    ring
  refine ⟨fun n t l x h g ↦ ⟨by unfold heatK; positivity, ?_, by simp [heatK, normSq], ?_, (S x h).deriv, fun m ↦ ?_⟩, fun s t x h g ↦ ⟨mass g, ?_⟩, fun n c V t x h ↦ ?_⟩
  · refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)))
    simp [normSq]; positivity
  · simp only [heatK, normSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm, mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul g.le, mul_assoc]
    congr 3
    · push_cast; ring
    · field_simp
  · have a := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < n / 2)).comp (tendsto_id.const_mul_atTop (by positivity : 0 < 4 * π))
    have b := (tendsto_const_nhds (x := -normSq n x)).div_atTop (tendsto_id.const_mul_atTop (four_pos (α := ℝ)))
    simpa [heatK] using a.mul b.rexp
  · have q y : heatK1 s (x - y) * heatK1 t y = heatK1 (s + t) x * heatK1 (s * t / (s + t)) (y - t * x / (s + t)) := by
      simp only [heatK1]
      rw [mul_mul_mul_comm _ (exp _), mul_mul_mul_comm _ (exp _), ← mul_rpow, ← mul_rpow, ← exp_add, ← exp_add]
      · congr 2 <;> field_simp
        ring
      all_goals positivity
    simp_rw [q, integral_const_mul]
    rw [integral_sub_right_eq_self (heatK1 _), mass (by positivity), mul_one]
  · intro u
    have e : deriv (fun s ↦ u s x) t - lap n (u t) x + c * u t x = 0 := by
      rw [show deriv (fun s ↦ u s x) t = _ from (((hasDerivAt_id t).const_mul (-c)).exp.mul (S x h)).deriv]
      simp [u, lap, pDeriv, Finset.mul_sum]
      ring
    have : 0 ≤ u t x := by unfold u heatK; positivity
    exact ⟨e, fun h ↦ by nlinarith⟩
