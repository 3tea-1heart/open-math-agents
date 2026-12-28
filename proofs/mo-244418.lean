import OMAStatements.S_mo_244418
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

section
open MeasureTheory Set Filter Topology intervalIntegral

lemma W28a_ii {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun s => (A s)⁻¹) volume a b :=
  ((hA.inv₀ fun s hs => (hpos s hs).ne').mono fun _ hx =>
    (lt_min ha hb).trans_le hx.1).intervalIntegrable

lemma W28a_pos {A : ℝ → ℝ} (hA : ContinuousOn A (Ioi 0)) (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) : 0 < ∫ s in a..b, (A s)⁻¹ :=
  intervalIntegral_pos_of_pos_on (W28a_ii hA hpos a b ha (ha.trans hab))
    (fun x hx => inv_pos.2 (hpos x (ha.trans hx.1))) hab

theorem OMA.solution : type_of% @OMA.S_mo_244418.main := by
  refine (and_iff_left_of_imp fun P => ⟨fun A hA hpos => ?_,
    fun c hc R₀ hR₀ M => ?_, fun n hn c hc => ?_⟩).2 fun A hA hpos R₀ R hR₀ hR => ?_
  · intro I f f'
    have hi := W28a_ii hA hpos
    have hRpos := hR₀.trans hR
    have hI : 0 < I := W28a_pos hA hpos _ _ hR₀ hR
    have hIcc : ∀ r ∈ Icc R₀ R, 0 < r := fun r hr => hR₀.trans_le hr.1
    have hcA : ContinuousOn A (Icc R₀ R) := hA.mono hIcc
    have hae : 0 ≤ᵐ[volume.restrict (Ioc R₀ R)] fun s => (A s)⁻¹ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => (inv_pos.2 (hpos u (hR₀.trans hu.1))).le
    have hv : ContinuousOn (fun s => (A s)⁻¹) (Ioi 0) := hA.inv₀ fun s hs => (hpos s hs).ne'
    have hd : ∀ r ∈ Icc R₀ R, HasDerivAt f (f' r) r ∧ A r * f' r = -I⁻¹ := fun r hr => by
      have h0 := hIcc r hr
      refine ⟨((integral_hasDerivAt_left (hi _ _ h0 hRpos) (hv.stronglyMeasurableAtFilter isOpen_Ioi r h0)
        (hv.continuousAt (Ioi_mem_nhds h0))).div_const I).congr_deriv (neg_div _ _), ?_⟩
      have := (hpos r h0).ne'
      simp only [f']; field_simp
    refine ⟨hI, div_self hI.ne', by simp [f], fun r hr => ⟨div_nonneg (integral_nonneg hr.2 fun u hu =>
        (inv_pos.2 (hpos u ((hIcc r hr).trans_le hu.1))).le) hI.le,
      (div_le_one hI).2 (integral_mono_interval hr.1 hr.2 le_rfl hae (hi _ _ hR₀ hRpos))⟩, hd,
      (and_iff_right_of_imp fun H => ?_).2 fun φ φ' h1 h2 h3 h4 => ?_⟩
    · simpa using (H f f' ((hcA.inv₀ fun r hr => (hpos r (hIcc r hr)).ne').div_const I).neg
        (fun r hr => (hd r hr).1) (div_self hI.ne') (by simp [f])).1
    · have hF : (∫ r in R₀..R, φ' r) = -1 := by
        rw [integral_eq_sub_of_hasDerivAt (fun x hx => h2 x (uIcc_of_le hR.le ▸ hx))
          (h1.intervalIntegrable_of_Icc hR.le), h3, h4, zero_sub]
      have h5 : IntervalIntegrable (fun r => φ' r ^ 2 * A r) volume R₀ R :=
        ((h1.pow 2).mul hcA).intervalIntegrable_of_Icc hR.le
      have h6 := (h1.intervalIntegrable_of_Icc (μ := volume) hR.le).const_mul (2 * I⁻¹)
      have h7 := (hi _ _ hR₀ hRpos).const_mul (I⁻¹ ^ 2)
      have e : (∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r) = (∫ r in R₀..R, (φ' r) ^ 2 * A r) - I⁻¹ := by
        rw [integral_congr (g := fun r => (φ' r) ^ 2 * A r + 2 * I⁻¹ * φ' r + I⁻¹ ^ 2 * (A r)⁻¹) fun r hr => ?_,
          intervalIntegral.integral_add (h5.add h6) h7, intervalIntegral.integral_add h5 h6,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hF]
        · linear_combination I⁻¹ * inv_mul_cancel₀ hI.ne'
        · have := (hpos r (hIcc r (uIcc_of_le hR.le ▸ hr))).ne'
          simp only [f']; field_simp; ring
      exact ⟨by linarith, sub_nonneg.1 (e ▸ integral_nonneg hR.le fun u hu =>
        mul_nonneg (sq_nonneg _) (hpos u (hIcc u hu)).le)⟩

  · intro cutoffDef harmonicDef integralDiv
    have hi := W28a_ii hA hpos
    have dh : integralDiv → harmonicDef := fun h R₀ hR₀ r hr => by
      have hJ : Tendsto (fun R => ∫ s in R₀..R, (A s)⁻¹) atTop atTop := tendsto_atTop_atTop.2 fun b =>
        let ⟨R₁, h1, h2⟩ := h R₀ hR₀ b
        ⟨R₁, fun R hR => h2.le.trans (integral_mono_interval le_rfl h1.le hR
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => (inv_pos.2 (hpos u (hR₀.trans hu.1))).le)
          (hi _ _ hR₀ (hR₀.trans (h1.trans_le hR))))⟩
      refine Tendsto.congr' ?_
        (by simpa using ((tendsto_const_nhds (x := ∫ s in R₀..r, (A s)⁻¹)).div_atTop hJ).const_sub 1)
      filter_upwards [hJ.eventually_gt_atTop 0, eventually_gt_atTop 0] with R h1 h2
      rw [← integral_interval_sub_left (hi _ _ hR₀ h2) (hi _ _ hR₀ (hR₀.trans_le hr)), sub_div, div_self h1.ne']
    have hd : harmonicDef → integralDiv := fun h R₀ hR₀ M => by
      by_contra! hM
      have a0 := lt_add_one R₀
      have hc := W28a_pos hA hpos _ _ hR₀ a0
      have := le_of_tendsto (h R₀ hR₀ _ a0.le) (b := 1 - (∫ s in R₀..R₀ + 1, (A s)⁻¹) / M) ?_
      · linarith [div_pos hc (hc.trans_le (hM _ a0))]
      filter_upwards [eventually_gt_atTop (R₀ + 1)] with R hR
      have h1 := a0.trans hR
      have hJ := W28a_pos hA hpos _ _ hR₀ h1
      rw [← integral_interval_sub_left (hi _ _ hR₀ (hR₀.trans h1)) (hi _ _ hR₀ (hR₀.trans a0)),
        sub_div, div_self hJ.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_left hc.le hJ (hM R h1)) 1
    have cd : cutoffDef → integralDiv := fun h R₀ hR₀ M => by
      obtain ⟨R, hR, δ, hδ, φ, φ', hc, hφ, -, h1, h0, hE⟩ := h R₀ hR₀ (|M| + 1)⁻¹ (by positivity)
      obtain ⟨hI, -, -, -, -, -, hD⟩ := P A hA hpos R₀ R hR₀ hR
      have := (inv_lt_inv₀ hI (by positivity)).1 ((hD φ φ' hc.continuousOn (fun r _ => hφ r)
        (h1 _ (by linarith)) (h0 R le_rfl)).2.trans_lt hE)
      exact ⟨R, hR, by linarith [le_abs_self M]⟩
    have dc : integralDiv → cutoffDef := fun h R₀ hR₀ ε hε => by
      set a := R₀ + 1 with ha_def
      have ha : 0 < a := by linarith
      obtain ⟨R₁, hR₁, hbig⟩ := h (a + 1) (by linarith) ε⁻¹
      set R := R₁ + 1 with hR_def
      set g : ℝ → ℝ := fun r => max 0 (min 1 (min (r - a) (R - r))) * (A (max r a))⁻¹ with hg_def
      have hAm : ∀ r, 0 < A (max r a) := fun r => hpos _ (ha.trans_le (le_max_right _ _))
      have hg : Continuous g := by
        have : Continuous fun r => A (max r a) :=
          hA.comp_continuous (by fun_prop) fun r => ha.trans_le (le_max_right r a)
        exact (by fun_prop : Continuous fun r => max 0 (min 1 (min (r - a) (R - r)))).mul
          (this.inv₀ fun r => (hAm r).ne')
      have hg0 : ∀ r, 0 ≤ g r := fun r => mul_nonneg (le_max_left _ _) (inv_nonneg.2 (hAm r).le)
      have hz : ∀ r, r ≤ a ∨ R ≤ r → g r = 0 := fun r hr => by
        have : min 1 (min (r - a) (R - r)) ≤ 0 := min_le_of_right_le <| hr.elim
          (fun _ => min_le_of_left_le (by linarith)) fun _ => min_le_of_right_le (by linarith)
        simp [g, max_eq_left this]
      have hgi : ∀ x y, IntervalIntegrable g volume x y := fun x y => hg.intervalIntegrable x y
      have hd : ∀ r, HasDerivAt (fun u => ∫ s in R₀..u, g s) (g r) r := fun r =>
        (hg.integral_hasStrictDerivAt R₀ r).hasDerivAt
      have hm := monotone_of_hasDerivAt_nonneg hd hg0
      have hGa : ∀ r ≤ a, (∫ s in R₀..r, g s) = 0 := fun r hr => integral_zero_ae <|
        .of_forall fun u hu => hz u (.inl (hu.2.trans (sup_le (by linarith) hr)))
      have hGR : ∀ r, R ≤ r → (∫ s in R₀..r, g s) = ∫ s in R₀..R, g s := fun r hr => by
        rw [← integral_add_adjacent_intervals (hgi R₀ R) (hgi R r), integral_zero_ae (a := R)
          (.of_forall fun u hu => hz u (.inr (uIoc_of_le hr ▸ hu).1.le)), add_zero]
      have hK : ε⁻¹ < ∫ s in R₀..R, g s := by
        refine hbig.trans_le ((integral_congr fun u hu => ?_).trans_le
          (integral_mono_interval (by linarith) hR₁.le (by linarith) (.of_forall hg0) (hgi _ _)))
        rw [uIcc_of_le hR₁.le] at hu
        have : min 1 (min (u - a) (R - u)) = 1 :=
          min_eq_left (le_min (by linarith [hu.1]) (by linarith [hu.2]))
        simp [g, this, max_eq_left (show a ≤ u by linarith [hu.1])]
      set K := ∫ s in R₀..R, g s
      have hK0 := (inv_pos.2 hε).trans hK
      have hG : ∀ r, 0 ≤ (∫ s in R₀..r, g s) ∧ (∫ s in R₀..r, g s) ≤ K := fun r =>
        ⟨(le_total r a).elim (fun h => (hGa r h).ge) fun h => (hGa a le_rfl).ge.trans (hm h),
          (le_total r R).elim (fun h => hm h) fun h => (hGR r h).le⟩
      refine ⟨R, by linarith, 1, one_pos, fun r => 1 - (∫ s in R₀..r, g s) / K, fun r => -(g r / K),
        (hg.div_const _).neg, fun r => ((hd r).div_const _).const_sub 1,
        fun r => ⟨sub_nonneg.2 ((div_le_one hK0).2 (hG r).2), sub_le_self _ (div_nonneg (hG r).1 hK0.le)⟩,
        fun r hr => by simp [hGa r hr], fun r hr => by simp [hGR r hr, hK0.ne'], ?_⟩
      have hcA : ContinuousOn A (Icc R₀ R) := hA.mono fun r hr => hR₀.trans_le hr.1
      refine (integral_mono_on (by linarith) ?_ ((hgi R₀ R).div_const (K ^ 2)) fun r hr => ?_).trans_lt ?_
      · exact (((hg.div_const K).neg.pow 2).continuousOn.mul hcA).intervalIntegrable_of_Icc (by linarith)
      · have : g r * A r ≤ 1 := by
          rcases le_total r a with h | h
          · simp [hz r (.inl h)]
          · simp only [g, max_eq_left h, inv_mul_cancel_right₀ (hpos r (ha.trans_le h)).ne']
            exact max_le zero_le_one (min_le_left _ _)
        rw [neg_sq, div_pow, div_mul_eq_mul_div, sq (g r), mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hg0 r) this) (sq_nonneg _)
      · rw [intervalIntegral.integral_div, sq, div_self_mul_self']
        exact inv_lt_of_inv_lt₀ hε hK
    exact ⟨⟨fun h => dh (cd h), fun h => dc (hd h)⟩, hd, dh⟩
  · have h : 0 < R₀ * Real.exp (c * (|M| + 1)) := by positivity
    refine ⟨_, lt_mul_of_one_lt_right hR₀ (Real.one_lt_exp_iff.2 (by positivity : 0 < c * (|M| + 1))), ?_⟩
    simp [integral_inv_of_pos hR₀ h, hR₀.ne', ← div_eq_mul_inv, hc.ne']
    linarith [le_abs_self M]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [Nat.reduceSubDiff]
    have F : ∀ a b : ℝ, 0 < a → 0 < b →
        (∫ s in a..b, (c * s ^ (k + 2))⁻¹) = ((a ^ (k + 1))⁻¹ - (b ^ (k + 1))⁻¹) / (c * (k + 1)) := by
      intro a b ha hb
      simp only [mul_inv, intervalIntegral.integral_const_mul, ← zpow_natCast, ← zpow_neg]
      rw [integral_zpow (.inr ⟨by omega, notMem_uIcc_of_lt ha hb⟩),
        show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega,
        show ((-((k + 2 : ℕ) : ℤ) : ℤ) : ℝ) + 1 = -((k : ℝ) + 1) by push_cast; ring,
        div_neg, ← neg_div, neg_sub, inv_mul_eq_div, div_div, mul_comm]
    refine ⟨fun h => ?_, fun R₀ r hR₀ hr => ⟨?_, pow_lt_one₀ (div_nonneg hR₀.le (hR₀.trans hr).le)
      ((div_lt_one (hR₀.trans hr)).2 hr) k.succ_ne_zero⟩⟩
    · obtain ⟨R, hR, hM⟩ := h 1 one_pos (1 / (c * (k + 1)))
      have h0 := one_pos.trans hR
      rw [F 1 R one_pos h0, one_pow, inv_one, div_lt_div_iff_of_pos_right (by positivity)] at hM
      have : 0 < (R ^ (k + 1))⁻¹ := by positivity
      linarith
    · have hu : Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop k.succ_ne_zero).inv_tendsto_atTop
      have := ((tendsto_const_nhds (x := (r ^ (k + 1))⁻¹)).sub hu).div
        ((tendsto_const_nhds (x := (R₀ ^ (k + 1))⁻¹)).sub hu) (by rw [sub_zero]; positivity)
      rw [sub_zero, sub_zero, inv_div_inv, ← div_pow] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      rw [Pi.div_apply, F r R (hR₀.trans hr) hR, F R₀ R hR₀ hR, div_div_div_cancel_right₀ (by positivity)]

end
