import OMAReductions.R_mo_14303_R2

-- Step mo-14303.R2.H1: hypothesis H1 of reduction mo-14303.R2
-- Credit: @Stewasev

open MeasureTheory Set Filter Topology in
theorem OMA.solution : OMA.R_mo_14303_R2.H1 := by
  unfold OMA.R_mo_14303_R2.H1
  intro U k a b u hu hE hab hint
  have h01 : ∀ y, 0 ≤ U y ∧ U y ≤ 1 := fun y => by
    refine ⟨sub_nonneg.2 (abs_le.2 ⟨?_, ?_⟩), sub_le_self _ (abs_nonneg _)⟩ <;>
      linarith [Int.floor_le (y / 2), Int.lt_floor_add_one (y / 2)]
  have hUc : Continuous U := by
    convert (ContinuousOn.comp_fract'' (f := fun t : ℝ => 1 - |2 * t - 1|) (by fun_prop)
      (by norm_num)).comp (continuous_id.div_const (2 : ℝ)) using 1
    ext y
    change 1 - |y - 2 * (⌊y / 2⌋ : ℤ) - 1| = 1 - |2 * (y / 2 - ⌊y / 2⌋) - 1|
    ring_nf
  have hUd : ∀ z : ℝ, z ∉ range ((↑) : ℤ → ℝ) → HasDerivAt U ((-1 : ℝ) ^ ⌊z⌋) z := fun z hz => by
    have h : U =ᶠ[𝓝 z] fun w => (-1 : ℝ) ^ ⌊z⌋ * (w - ⌊z⌋ - 1 / 2) + 1 / 2 := by
      filter_upwards [Ioo_mem_nhds ((Int.floor_le z).lt_of_ne fun h => hz ⟨_, h⟩)
        (Int.lt_floor_add_one z)] with w hw
      show 1 - |w - 2 * (⌊w / 2⌋ : ℤ) - 1| = _
      obtain ⟨q, hq | hq⟩ := Int.even_or_odd' ⌊z⌋ <;> rw [hq] at hw ⊢ <;> push_cast at hw ⊢ <;>
        rw [show ⌊w / 2⌋ = q from Int.floor_eq_iff.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩]
      · rw [abs_of_neg (by linarith [hw.2]), (even_two_mul q).neg_one_zpow]; ring
      · rw [abs_of_pos (by linarith [hw.1]), (odd_two_mul_add_one q).neg_one_zpow]; ring
    simpa using ((((hasDerivAt_id z).sub_const (⌊z⌋ : ℝ)).sub_const (1 / 2)).const_mul
      ((-1 : ℝ) ^ ⌊z⌋)).add_const (1 / 2) |>.congr_of_eventuallyEq h
  have hr : ∀ y, 0 < u ^ 2 + 2 * (U (y + k) - U (a + k)) := fun y => by linarith [(h01 (y + k)).1]
  let W : ℝ → ℝ := fun y => √(u ^ 2 + 2 * (U (y + k) - U (a + k)))
  have hW : ∀ y, 0 < W y := fun y => Real.sqrt_pos.2 (hr y)
  have hWc : Continuous W := by fun_prop
  let T : ℝ → ℝ := fun y => k + ∫ z in a..y, (W z)⁻¹
  have hTd : ∀ y, HasDerivAt T (W y)⁻¹ y := fun y =>
    ((hWc.inv₀ fun y => (hW y).ne').integral_hasStrictDerivAt a y).hasDerivAt.const_add _
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun y => (hTd y).continuousAt
  have hTm : StrictMono T := strictMono_of_hasDerivAt_pos hTd fun y => inv_pos.2 (hW y)
  have hTa : T a = k := by simp [T]
  have hTs : Function.Surjective T := fun t => by
    have hC : 0 < (√(u ^ 2 + 2))⁻¹ := by positivity
    have h := mul_sub_le_image_sub_of_le_deriv (fun y => (hTd y).differentiableAt)
      (C := (√(u ^ 2 + 2))⁻¹) fun y => by
        rw [(hTd y).deriv]
        exact inv_anti₀ (hW y) (Real.sqrt_le_sqrt (by linarith [(h01 (y + k)).2, (h01 (a + k)).1]))
    obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ (√(u ^ 2 + 2))⁻¹ * R = |t - k| :=
      ⟨_, by positivity, mul_div_cancel₀ _ hC.ne'⟩
    have h1 := h (show a ≤ a + R by linarith)
    have h2 := h (show a - R ≤ a by linarith)
    rw [add_sub_cancel_left, hR, hTa] at h1
    rw [sub_sub_cancel, hR, hTa] at h2
    exact intermediate_value_univ (a - R) (a + R) hTc
      ⟨by linarith [neg_abs_le (t - k)], by linarith [le_abs_self (t - k)]⟩
  let e := hTm.orderIsoOfSurjective T hTs
  have hxa : e.symm k = a := e.symm_apply_eq.2 hTa.symm
  have hxb : e.symm (k + 1) = b := e.symm_apply_eq.2 (congrArg ((k : ℝ) + ·) hint).symm
  have hxc : Continuous e.symm := e.symm.toHomeomorph.continuous
  have hxd : ∀ t, HasDerivAt e.symm (W (e.symm t)) t := fun t => by
    simpa using (hTd (e.symm t)).of_local_left_inverse hxc.continuousAt (inv_ne_zero (hW _).ne')
      (.of_forall e.apply_symm_apply)
  have hvc := hWc.comp hxc
  refine ⟨e.symm, fun t => W (e.symm t), hxc.continuousOn, hvc.continuousOn, hxa, hxb,
    by simp [W, hxa, hu.le], congrArg W hxb, fun t ht => ⟨?_, ?_⟩⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hxd s)
      (hvc.intervalIntegrable _ _), hxa, add_sub_cancel]
  · rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => W (e.symm t)) _ ht.1
      ((countable_range ((↑) : ℤ → ℝ)).preimage ((add_left_injective (k : ℝ)).comp e.symm.injective))
      hvc.continuousOn (fun s hs => ?_) ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_zpow, EventuallyLE]))]
    · simp [W, hxa, hu.le]
    · have h := ((((hUd _ hs.2).comp s ((hxd s).add_const (k : ℝ))).sub_const
        (U (a + k))).const_mul 2 |>.const_add (u ^ 2)).sqrt (hr (e.symm s)).ne'
      refine h.congr_deriv ((mul_div_mul_left _ _ two_ne_zero).trans
        ((mul_div_cancel_right₀ _ (hW (e.symm s)).ne').trans ?_))
      rw [Int.floor_eq_iff.2 ⟨hs.1.1.le, hs.1.2.trans_le ht.2⟩, add_comm, ← Int.floor_add_intCast]
      rfl
