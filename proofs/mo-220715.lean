import OMAStatements.S_mo_220715
import Mathlib

/-! A moving front, as in the previous proof, with a simpler profile: `u t x = exp (t - x)` for `x < t` and `0` beyond, so the flux is just `-u`. The law is
`β t s = max (s - 1) 0 + t * max (s - 2.8) 0`; its time dependent part starts above every value of `u`. Both weak equations come from one integration by
parts (`K`, with `c = 1` and `c = 0`). For the last claim, at almost every `x` the primitive in time is continuous but agrees with `u` at rational times,
where `u` jumps from `0` to at least `1` across `t = x`. -/

open OMA.S_mo_220715 MeasureTheory Real Filter Topology Set Function

theorem A {t : ℝ} (h : t ∈ I) (f : ℝ → ℝ) : ∫ x, (Iio t).indicator f x ∂μ = ∫ x in (0:ℝ)..t, f x := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le h.1, ← integral_Ico_eq_integral_Ioc]
  congr 2
  ext; grind [mem_Icc]

theorem K {φ : ℝ → ℝ} (h : test φ) (c t : ℝ) : ∫ x in (0:ℝ)..t, (exp (t - x) - c) * deriv φ x = (1 - c) * φ t + ∫ x in (0:ℝ)..t, exp (t - x) * φ x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun x ↦ -exp (t - x)) (fun x _ ↦ by simpa using ((hasDerivAt_id' x).const_sub t).exp.sub_const c) (fun x _ ↦ (h.1.differentiable one_ne_zero x).hasDerivAt) (Continuous.intervalIntegrable (by fun_prop) _ _) ((h.1.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp [h.2.1]

theorem OMA.solution : type_of% @OMA.S_mo_220715.main := by
  let u (t : ℝ) := (Iio t).indicator fun x ↦ exp (t - x)
  have U : Measurable (uncurry u) :=
    Measurable.indicator (f := fun p : ℝ × ℝ ↦ exp (p.1 - p.2)) (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
  have M t : Measurable (u t) := U.of_uncurry_left
  have B {t x} (h : t ∈ I) (i : x ∈ I) : 0 ≤ u t x ∧ u t x ≤ 2.8 ∧ max (u t x - 2.8) 0 = 0 := by
    have := exp_le_exp.2 (by grind : t - x ≤ 1)
    have := exp_one_lt_d9
    obtain j | j := lt_or_ge x t <;> simp [u, j, exp_nonneg] <;> linarith
  have R := @ae_restrict_of_forall_mem _ _ volume I measurableSet_Icc
  have L {t} (h : t ∈ I) : MemLp (u t) 2 μ :=
    .of_bound (M t).aestronglyMeasurable 3 (R fun x i ↦ abs_le.2 (by grind))
  refine ⟨fun t s ↦ max (s - 1) 0 + t * max (s - 2.8) 0, u, fun t x ↦ -u t x, ⟨by unfold uncurry; fun_prop, fun s ↦ by fun_prop, fun t h ↦ ⟨fun x y i ↦ by have := h.1; dsimp; gcongr, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩, ⟨fun x h ↦ by simp [u, h.1], fun t h ↦ L h, fun s h ↦ ?_⟩, ⟨by unfold uncurry; have := U; fun_prop, U.neg, ⟨18, fun t h ↦ ⟨(L h).mono (by have := M t; fun_prop) (R fun x i ↦ by simp; grind), (L h).neg, ?_⟩⟩, fun t h φ i ↦ ?_⟩, fun t h φ i ↦ ?_, fun ⟨g, h, H⟩ ↦ ?_⟩
  · rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 9) (.of_forall fun t ↦ (((M t).sub (M s)).pow_const 2).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · refine eventually_mem_nhdsWithin.mono fun t i ↦ R fun x j ↦ ?_
      have := B i j
      have := B h j
      simp
      nlinarith
    · filter_upwards [Measure.ae_ne μ s] with x j
      have := ((ContinuousOn.continuousAt_indicator (s := Ioi x) (f := fun t ↦ exp (t - x)) (by fun_prop) (by simpa using j.symm)).tendsto.sub_const (u s x)).pow 2
      simpa [u, indicator] using this.mono_left nhdsWithin_le_nhds
  · refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const 18) (R fun x i ↦ ?_)).trans_eq (by simp)
    have := B h i
    have : max (u t x - 1) 0 ≤ 3 := by grind
    simp [*]
    nlinarith [le_max_right (u t x - 1) 0]
  · refine (integral_congr_ae (g := (Iio t).indicator fun x ↦ (exp (t - x) - 1) * deriv φ x) (R fun x j ↦ ?_)).trans ?_
    · have := (B h j).2.2
      obtain j | j := lt_or_ge x t <;> simp_all [u, le_of_lt]
    · simp_rw [u, neg_mul, integral_neg, neg_neg, ← indicator_mul_left, A h, K i 1]
      simp
  · have Q s : ∫ x in (0:ℝ)..s, exp (s - x) * φ x = exp s * ∫ x in (0:ℝ)..s, exp (-x) * φ x := by
      simp [← intervalIntegral.integral_const_mul, ← mul_assoc, ← exp_add, sub_eq_add_neg]
    have k := K i 0 t
    simp [Q] at k
    simp_rw [u, neg_mul, integral_neg, neg_neg, ← indicator_mul_left, A (Ioo_subset_Icc_self h), k]
    have c := i.1.continuous
    refine (((hasDerivAt_exp t).mul ((by fun_prop : Continuous fun x ↦ exp (-x) * φ x).integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [← mul_assoc, ← exp_add, add_comm]
    · filter_upwards [Icc_mem_nhds h.1 h.2] with s j
      simp [A j, Q]
  · have : (ae μ).NeBot := ae_neBot.2 (by simp)
    have i : ∀ᵐ x ∂μ, x ∈ Ioo 0 1 := by
      rw [μ, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have ⟨x, k, m, i⟩ := ((ae_all_iff.2 fun q : ℚ ↦ eventually_imp_distrib_left.2 (H q)).and (h.prod_left_ae.and i)).exists
    have n := Icc_mem_nhds i.1 i.2
    have F : ContinuousAt (fun t ↦ ∫ s in (0:ℝ)..t, g s x) x := (intervalIntegral.continuousOn_primitive_interval (b := 1) (by rwa [uIcc_of_le zero_le_one])).continuousAt (by simpa using n)
    have ⟨c, d, e, S⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((F.eventually (Metric.ball_mem_nhds _ one_half_pos)).and n)
    have ⟨p, p1, p2⟩ := exists_rat_btwn e.1
    have ⟨q, q1, q2⟩ := exists_rat_btwn e.2
    have ⟨P, y⟩ := S ⟨p1, p2.trans e.2⟩
    have ⟨Q, z⟩ := S ⟨e.1.trans q1, q2⟩
    have v := k p y
    have w := k q z
    have := one_le_exp (sub_pos.2 q1).le
    simp [u, p2.le, q1, i.1.le, dist_eq] at v w P Q
    grind
