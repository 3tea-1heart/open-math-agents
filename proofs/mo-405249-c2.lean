import OMAStatements.S_mo_405249_c2

namespace OMA.P_mo_405249_c2

open MeasureTheory Set Filter Topology OMA.S_mo_405249_c2

lemma volume_image_null {f : ℝ → ℝ} {K : NNReal} {s : Set ℝ} (hf : LipschitzOnWith K f s)
    (hs : volume s = 0) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hs, mul_zero] at h
  simpa using h

lemma char_mono {c : ℝ → ℝ} {ε T x₀ τ : ℝ} {x : ℝ → ℝ} (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (h : IsCharacteristic c T x₀ τ x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    ε * (t - s) ≤ x t - x s := by
  obtain ⟨h1, h2, ⟨K, hK⟩, h4, h5, h6, h7⟩ := h
  have hac : AbsolutelyContinuousOnInterval x s t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rw [uIcc_of_le hst]
    exact hK.mono (Icc_subset_Icc hs ht)
  rw [← hac.integral_deriv_eq_sub]
  have h8 : ∫ _ in s..t, ε = ε * (t - s) := by simp [mul_comm]
  rw [← h8]
  apply intervalIntegral.integral_mono_ae_restrict hst (by simp) hac.intervalIntegrable_deriv
  have h0 : ∀ᵐ r : ℝ, r ≠ τ := by simp [ae_iff]
  have h0' : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h6, h0, h0'] with r hr hr1 hr2 hr3
  have hr4 : r ∈ Ioo 0 τ := ⟨lt_of_le_of_ne (hs.trans hr3.1) (Ne.symm hr2),
    lt_of_le_of_ne (hr3.2.trans ht) hr1⟩
  rw [(hr hr4).deriv]
  exact (hc _ (h5 r hr4)).le

lemma char_cov {c : ℝ → ℝ} {ε T x₀ τ : ℝ} {x : ℝ → ℝ} (hε : 0 < ε)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (h : IsCharacteristic c T x₀ τ x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    IntegrableOn (fun y => 1 / c y) (Ioo (x s) (x t)) ∧
      ∫ y in Ioo (x s) (x t), 1 / c y = t - s := by
  have hmono : StrictMonoOn x (Icc 0 τ) := by
    intro a ha b hb hab
    have := char_mono hc h ha.1 hab.le hb.2
    have h' : 0 < ε * (b - a) := mul_pos hε (sub_pos.2 hab)
    linarith
  obtain ⟨h1, h2, ⟨K, hK⟩, h4, h5, h6, h7⟩ := h
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 h6)
  have hsub : Icc s t ⊆ Icc 0 τ := Icc_subset_Icc hs ht
  have hsub' : Ioo s t ⊆ Icc 0 τ := Ioo_subset_Icc_self.trans hsub
  set A := Ioo s t \ N with hA
  have hAm : MeasurableSet A := measurableSet_Ioo.diff hN2
  have hd : ∀ r ∈ A, HasDerivAt x (c (x r)) r := by
    intro r hr
    by_contra hcon
    apply hr.2
    apply hN1
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨⟨hs.trans_lt hr.1.1, hr.1.2.trans_le ht⟩, hcon⟩
  have hinj : InjOn x A := (hmono.injOn).mono (sdiff_subset.trans hsub')
  have himg : x '' A =ᵐ[volume] Ioo (x s) (x t) := by
    have hle : x '' A ⊆ Ioo (x s) (x t) := by
      rintro _ ⟨r, hr, rfl⟩
      have hr' := hsub' hr.1
      exact ⟨hmono (hsub ⟨le_rfl, hst⟩) hr' hr.1.1, hmono hr' (hsub ⟨hst, le_rfl⟩) hr.1.2⟩
    apply (ae_eq_set).2
    refine ⟨by rw [sdiff_eq_empty.2 hle]; simp, ?_⟩
    have hz : volume (x '' (N ∩ Icc 0 τ)) = 0 :=
      volume_image_null (hK.mono inter_subset_right) (measure_mono_null inter_subset_left hN3)
    refine measure_mono_null ?_ hz
    rintro y ⟨hy, hy'⟩
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo hst (hK.continuousOn.mono hsub) hy
    refine ⟨r, ⟨?_, hsub' hr⟩, rfl⟩
    by_contra hcon
    exact hy' ⟨r, ⟨hr, hcon⟩, rfl⟩
  have hone : ∀ r ∈ A, |c (x r)| • (1 / c (x r)) = (1 : ℝ) := by
    intro r hr
    have hpos : 0 < c (x r) := hε.trans (hc _ (h5 r ⟨hs.trans_lt hr.1.1, hr.1.2.trans_le ht⟩))
    rw [abs_of_pos hpos, smul_eq_mul]
    field_simp
  have hvA : volume A = ENNReal.ofReal (t - s) := by
    rw [hA, measure_sdiff_null hN3, Real.volume_Ioo]
  constructor
  · apply IntegrableOn.congr_set_ae _ himg.symm
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul hAm
      (fun r hr => (hd r hr).hasDerivWithinAt) hinj]
    apply (integrableOn_congr_fun hone hAm).2
    apply integrableOn_const
    · rw [hvA]; exact ENNReal.ofReal_ne_top
    · simp
  · rw [← setIntegral_congr_set himg, integral_image_eq_integral_abs_deriv_smul hAm
      (fun r hr => (hd r hr).hasDerivWithinAt) hinj, setIntegral_congr_fun hAm hone]
    simp [Measure.real, hvA, hst]

/-- One right-sided piece, in terms of positions. -/
lemma piece {c : ℝ → ℝ} {ε T x₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y) (hx : x₀ ∈ Ico (0 : ℝ) 1)
    (h : HasUniqueCharacteristic c T x₀) :
    ∃ e K : ℝ, x₀ < e ∧ (e = 1 ∨ x₀ + ε * T ≤ e) ∧ 0 ≤ K ∧
      IntegrableOn (fun y => 1 / c y) (Ioo x₀ e) ∧
      ∀ y z, x₀ ≤ y → y ≤ z → z ≤ e → z - y ≤ K * ∫ r in Ioo y z, 1 / c r := by
  obtain ⟨τ, x, hch, -⟩ := h
  have hcov := fun s t hs hst ht => char_cov (s := s) (t := t) hε hc hch hs hst ht
  have hm := fun s t hs hst ht => char_mono (s := s) (t := t) hc hch hs hst ht
  obtain ⟨h1, h2, ⟨K, hK⟩, h4, h5, h6, h7⟩ := hch
  have h8 := hm 0 τ le_rfl h1.le le_rfl
  refine ⟨x τ, K, ?_, ?_, K.2, ?_, ?_⟩
  · have := mul_pos hε h1
    rw [h4] at h8; linarith
  · rcases h7 with h7 | h7
    · right; rw [h4, h7] at h8; rw [h7]; linarith
    · left; exact h7
  · have := (hcov 0 τ le_rfl h1.le le_rfl).1
    rwa [h4] at this
  · intro y z hy hyz hz
    have hy' : y ∈ Icc (x 0) (x τ) := ⟨by rw [h4]; exact hy, hyz.trans hz⟩
    have hz' : z ∈ Icc (x 0) (x τ) := ⟨by rw [h4]; exact hy.trans hyz, hz⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h1.le hK.continuousOn hy'
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h1.le hK.continuousOn hz'
    have hst : s ≤ t := by
      by_contra hcon
      push Not at hcon
      have := hm t s ht.1 hcon.le hs.2
      have := mul_pos hε (sub_pos.2 hcon)
      linarith
    rw [(hcov s t hs.1 hst ht.2).2]
    have := hK.dist_le_mul t ht s hs
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyz),
      abs_of_nonneg (sub_nonneg.2 hst)] at this
    exact this

/-- `1/c` on `(0,1)`, and `1` elsewhere. -/
noncomputable def kk (c : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical exact if y ∈ Ioo (0 : ℝ) 1 then 1 / c y else 1

noncomputable def bb (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, kk c y

lemma kk_in {c : ℝ → ℝ} {y : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) : kk c y = 1 / c y := by simp [kk, h]
lemma kk_out {c : ℝ → ℝ} {y : ℝ} (h : y ∉ Ioo (0 : ℝ) 1) : kk c y = 1 := by
  simp only [kk, h, if_false]

lemma left_start {ε T p : ℝ} (hε : 0 < ε) (hT : 0 < T) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ q ∈ Ioo (0 : ℝ) 1, q < p ∧ p < q + ε * T := by
  have := mul_pos hε hT
  refine ⟨max (p - ε * T / 2) (p / 2), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact lt_max_of_lt_right (by linarith [hp.1])
  · exact max_lt (by linarith [hp.2]) (by linarith [hp.1, hp.2])
  · exact max_lt (by linarith) (by linarith [hp.1])
  · linarith [le_max_left (p - ε * T / 2) (p / 2)]

lemma integrable_one_div {c : ℝ → ℝ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (h : ∀ x₀ ∈ Ico (0 : ℝ) 1, HasUniqueCharacteristic c T x₀) :
    IntegrableOn (fun y => 1 / c y) (Ioo 0 1) := by
  have h1 : LocallyIntegrableOn (fun y => 1 / c y) (Ioo 0 1) := by
    intro p hp
    obtain ⟨q, hq, hqp, hpq⟩ := left_start hε hT hp
    obtain ⟨e, K, he, he', -, hI, -⟩ := piece hε hT hc ⟨hq.1.le, hq.2⟩ (h q ⟨hq.1.le, hq.2⟩)
    refine ⟨Ioo q e, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hqp ?_), hI⟩
    rcases he' with rfl | he'
    · exact hp.2
    · linarith
  have h2 := h1.aestronglyMeasurable
  refine Integrable.of_bound h2 (1 / ε) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun y hy => ?_
  have := hc y hy
  have h3 : 0 < c y := hε.trans this
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le hε this.le

lemma kk_pos {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y) (y : ℝ) :
    0 < kk c y := by
  by_cases h : y ∈ Ioo (0 : ℝ) 1
  · rw [kk_in h]
    have : 0 < c y := hε.trans (hc y h)
    positivity
  · rw [kk_out h]; exact one_pos

lemma kk_le {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y) (y : ℝ) :
    kk c y ≤ 1 / ε + 1 := by
  have h0 : 0 < 1 / ε := by positivity
  by_cases h : y ∈ Ioo (0 : ℝ) 1
  · rw [kk_in h]
    have := one_div_le_one_div_of_le hε (hc y h).le
    linarith
  · rw [kk_out h]; linarith

lemma kk_li {c : ℝ → ℝ} (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) :
    LocallyIntegrable (kk c) volume := by
  have h1 : kk c = (Ioo (0 : ℝ) 1).indicator (fun y => 1 / c y) +
      (Ioo (0 : ℝ) 1)ᶜ.indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases h : y ∈ Ioo (0 : ℝ) 1
    · simp only [kk_in h, Pi.add_apply, indicator_of_mem h]
      rw [indicator_of_notMem (by simpa using h)]; simp
    · simp only [kk_out h, Pi.add_apply, indicator_of_notMem h]
      rw [indicator_of_mem (by simpa using h)]; simp
  rw [h1]
  apply LocallyIntegrable.add
  · exact (hI.integrable_indicator measurableSet_Ioo).locallyIntegrable
  · exact (locallyIntegrable_const _).indicator measurableSet_Ioo.compl

lemma kk_ii {c : ℝ → ℝ} (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) (a b : ℝ) :
    IntervalIntegrable (kk c) volume a b :=
  (LocallyIntegrable.integrableOn_isCompact (kk_li hI) isCompact_uIcc).intervalIntegrable

lemma ae_Ioo_of_Ioc (a b : ℝ) : ∀ᵐ y : ℝ, y ∈ Ioc a b → y ∈ Ioo a b := by
  have h0 : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff]
  filter_upwards [h0] with y hy hy'
  exact ⟨hy'.1, lt_of_le_of_ne hy'.2 hy⟩

lemma bb_eq {c : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : bb c x = beta c x := by
  unfold bb beta
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_Ioo_of_Ioc 0 x] with y hy hy'
  rw [uIoc_of_le hx.1] at hy'
  have := hy hy'
  exact kk_in ⟨this.1, this.2.trans_le hx.2⟩

lemma bb_sub {c : ℝ → ℝ} (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) (y z : ℝ) :
    bb c z - bb c y = ∫ r in y..z, kk c r :=
  intervalIntegral.integral_interval_sub_left ((kk_ii hI _ _))
    ((kk_ii hI _ _))

lemma bb_sub' {c : ℝ → ℝ} (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) {y z : ℝ}
    (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    bb c z - bb c y = ∫ r in Ioo y z, 1 / c r := by
  rw [bb_sub hI, intervalIntegral.integral_of_le hyz, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact kk_in ⟨hy.trans_lt hr.1, hr.2.trans_le hz⟩

lemma bb_zero {c : ℝ → ℝ} : bb c 0 = 0 := by simp [bb]

lemma bb_strictMono {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) : StrictMono (bb c) := by
  intro y z hyz
  rw [← sub_pos, bb_sub hI]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (kk_ii hI _ _)
    (fun r _ => kk_pos hε hc r) hyz

lemma bb_lip {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) : ∃ L, LipschitzWith L (bb c) := by
  refine ⟨Real.toNNReal (1 / ε + 1), LipschitzWith.of_dist_le_mul fun z y => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, bb_sub hI, Real.coe_toNNReal _ (by positivity)]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r _
  rw [Real.norm_eq_abs, abs_of_pos (kk_pos hε hc r)]
  exact kk_le hε hc r

lemma bb_surj {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) : Function.Surjective (bb c) := by
  obtain ⟨L, hL⟩ := bb_lip hε hc hI
  apply hL.continuous.surjective
  · have h : ∀ x, 1 ≤ x → bb c 1 + (x - 1) = bb c x := by
      intro x hx
      have h1 := bb_sub hI 1 x
      have h2 : ∫ r in (1 : ℝ)..x, kk c r = ∫ _ in (1 : ℝ)..x, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le hx] at hr
        exact kk_out (fun hcon => by linarith [hcon.2, hr.1])
      rw [h2] at h1
      simp at h1
      linarith
    apply Tendsto.congr' (f₁ := fun x => bb c 1 + (x - 1))
    · filter_upwards [eventually_ge_atTop 1] with x hx using h x hx
    · exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  · have h : ∀ x, x ≤ 0 → x = bb c x := by
      intro x hx
      have h1 := bb_sub hI x 0
      have h2 : ∫ r in x..(0 : ℝ), kk c r = ∫ _ in x..(0 : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall fun r hr => ?_
        rw [uIoc_of_le hx] at hr
        exact kk_out (fun hcon => by linarith [hcon.1, hr.2])
      rw [h2, bb_zero] at h1
      simp at h1
      linarith
    apply Tendsto.congr' (f₁ := fun x => x)
    · filter_upwards [eventually_le_atBot 0] with x hx using h x hx
    · exact tendsto_id

lemma bb_ae_deriv {c : ℝ → ℝ} (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) :
    ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt (bb c) (1 / c x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (kk_li hI)] with x hx hx'
  have := hx 0
  rwa [kk_in hx'] at this

lemma bb_deriv {c : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1))
    (hcc : ContinuousOn c (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (bb c) (1 / c x) x := by
  have hco : ContinuousOn (kk c) (Ioo 0 1) := by
    apply ContinuousOn.congr (f := fun y => 1 / c y)
    · exact continuousOn_const.div hcc (fun y hy => (hε.trans (hc y hy)).ne')
    · intro y hy; exact kk_in hy
  have := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
    (kk_ii hI _ _)
    (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  rwa [kk_in hx] at this

lemma inv_local {c : ℝ → ℝ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (h : ∀ x₀ ∈ Ico (0 : ℝ) 1, HasUniqueCharacteristic c T x₀)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ q e, (q < p ∨ q = 0) ∧ p < e ∧ ∀ y z, 0 ≤ y → q ≤ y → y ≤ z → z ≤ e →
      z - y ≤ K * (bb c z - bb c y) := by
  have key : ∃ q ∈ Ico (0 : ℝ) 1, (q < p ∨ q = 0) ∧ p < q + ε * T := by
    rcases eq_or_lt_of_le hp.1 with h0 | h0
    · exact ⟨0, by simp, Or.inr rfl, by rw [← h0]; linarith [mul_pos hε hT]⟩
    · obtain ⟨q, hq, h1, h2⟩ := left_start hε hT ⟨h0, hp.2⟩
      exact ⟨q, ⟨hq.1.le, hq.2⟩, Or.inl h1, h2⟩
  obtain ⟨q, hq, h1, h2⟩ := key
  obtain ⟨e, K, he, he', hK, -, hH⟩ := piece hε hT hc hq (h q hq)
  refine ⟨K, hK, q, min e 1, h1, ?_, ?_⟩
  · apply lt_min _ hp.2
    rcases he' with rfl | he'
    · exact hp.2
    · linarith
  · intro y z hy0 hy hyz hz
    rw [bb_sub' hI hy0 hyz (hz.trans (min_le_right _ _))]
    exact hH y z hy hyz (hz.trans (min_le_left _ _))

/-- The inverse of `bb` on `ℝ`. -/
lemma exists_inv {c : ℝ → ℝ} {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hc : ∀ y ∈ Ioo (0 : ℝ) 1, ε < c y)
    (h : ∀ x₀ ∈ Ico (0 : ℝ) 1, HasUniqueCharacteristic c T x₀)
    (hI : IntegrableOn (fun y => 1 / c y) (Ioo 0 1)) :
    ∃ X : ℝ → ℝ, (∀ x, X (bb c x) = x) ∧ (∀ s, bb c (X s) = s) ∧ StrictMono X ∧ Continuous X ∧
      LocallyLipschitzOn (Ico 0 (bb c 1)) X := by
  have hm := bb_strictMono hε hc hI
  let e := hm.orderIsoOfSurjective _ (bb_surj hε hc hI)
  have he : ∀ x, e x = bb c x := fun x => rfl
  have e1 : ∀ x, e.symm (bb c x) = x := fun x => e.symm_apply_apply x
  have e2 : ∀ s, bb c (e.symm s) = s := fun s => e.apply_symm_apply s
  refine ⟨e.symm, e1, e2, e.symm.strictMono, e.symm.continuous, ?_⟩
  intro s hs
  have hp : e.symm s ∈ Ico (0 : ℝ) 1 := by
    constructor
    · rw [← hm.le_iff_le, bb_zero, e2]; exact hs.1
    · rw [← hm.lt_iff_lt, e2]; exact hs.2
  obtain ⟨K, hK, q, r, hq, hr, hH⟩ := inv_local hε hT hc h hI hp
  have hle : ∀ y z, 0 ≤ y → q ≤ e.symm y → y ≤ z → e.symm z ≤ r →
      |e.symm z - e.symm y| ≤ K * |z - y| := by
    intro y z hy0 hy hyz hz
    have h1 := hH (e.symm y) (e.symm z) (by rw [← hm.le_iff_le, bb_zero, e2]; exact hy0) hy
      (e.symm.monotone hyz) hz
    rw [e2, e2] at h1
    rwa [abs_of_nonneg (sub_nonneg.2 (e.symm.monotone hyz)), abs_of_nonneg (sub_nonneg.2 hyz)]
  refine ⟨K.toNNReal, {y | 0 ≤ y ∧ q ≤ e.symm y ∧ e.symm y ≤ r}, ?_, ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[Ico 0 (bb c 1)] s, e.symm y < r :=
      (e.symm.continuous.continuousAt.eventually (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ y in 𝓝[Ico 0 (bb c 1)] s, q ≤ e.symm y := by
      rcases hq with hq | hq
      · filter_upwards [(e.symm.continuous.continuousAt.eventually
          (lt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds] with y hy using hy.le
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hq, ← hm.le_iff_le, bb_zero, e2]; exact hy.1
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y h3 h4 h5 using ⟨h5.1, h4, h3.le⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
    rcases le_total y z with hyz | hyz
    · rw [abs_sub_comm, abs_sub_comm y z]
      exact hle y z hy.1 hy.2.1 hyz hz.2.2
    · exact hle z y hz.1 hz.2.1 hyz hy.2.2

lemma llo_comp {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]
    {g : β → γ} {f : α → β} {s : Set α} {t : Set β} (hg : LocallyLipschitzOn t g)
    (hf : LocallyLipschitzOn s f) (hm : MapsTo f s t) : LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨K, U, hU, hK⟩ := hf hx
  obtain ⟨K', U', hU', hK'⟩ := hg (hm hx)
  have h1 : f ⁻¹' U' ∈ 𝓝[s] x := (hf.continuousOn x hx).tendsto_nhdsWithin hm hU'
  exact ⟨K' * K, U ∩ f ⁻¹' U', inter_mem hU h1,
    hK'.comp (hK.mono inter_subset_left) (fun y hy => hy.2)⟩

lemma llo_congr {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {g f : α → β} {s : Set α} (hf : LocallyLipschitzOn s f) (h : EqOn g f s) :
    LocallyLipschitzOn s g := by
  intro x hx
  obtain ⟨K, U, hU, hK⟩ := hf hx
  refine ⟨K, U ∩ s, inter_mem hU self_mem_nhdsWithin, ?_⟩
  intro y hy z hz
  rw [h hy.2, h hz.2]
  exact hK hy.1 hz.1

lemma llo_of_lip {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {f : α → β} {s : Set α} {K : NNReal} (hf : LipschitzWith K f) : LocallyLipschitzOn s f :=
  fun _ _ => ⟨K, univ, univ_mem, hf.lipschitzOnWith⟩

lemma ae_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} {O : Set E} (hO : IsOpen O) (hu : LocallyLipschitzOn O u) :
    ∀ᵐ p ∂μ, p ∈ O → DifferentiableAt ℝ u p := by
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro p hp
  simp only [mem_ofPred_eq, Classical.not_imp] at hp
  obtain ⟨K, U, hU, hK⟩ := hu hp.1
  rw [hO.nhdsWithin_eq hp.1] at hU
  obtain ⟨U', hU', hUo, hpU⟩ := mem_nhds_iff.1 hU
  refine ⟨_, inter_mem_nhdsWithin _ (hUo.mem_nhds hpU), ?_⟩
  have h := (hK.mono hU').ae_differentiableWithinAt_of_mem (μ := μ)
  rw [ae_iff] at h
  refine measure_mono_null ?_ h
  rintro q ⟨hq, hq'⟩
  simp only [mem_ofPred_eq, Classical.not_imp] at hq ⊢
  exact ⟨hq', fun hcon => hq.2 (hcon.differentiableAt (hUo.mem_nhds hq'))⟩

lemma const_seg {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h1 : ContinuousOn φ (Icc a b))
    (h2 : LocallyLipschitzOn (Ioo a b) φ)
    (h3 : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt φ 0 t) : φ a = φ b := by
  have key : ∀ r ∈ Ioo a b, ∀ t ∈ Ioo a b, φ r = φ t := by
    intro r hr t ht
    have hsub : uIcc r t ⊆ Ioo a b := by
      intro y hy
      exact ⟨(lt_min hr.1 ht.1).trans_le hy.1, hy.2.trans_lt (max_lt hr.2 ht.2)⟩
    obtain ⟨K, hK⟩ := (h2.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
    obtain ⟨C, hC⟩ := hK.absolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero (by
      filter_upwards [h3] with y hy hy' using hy (hsub hy'))
    rw [hC r left_mem_uIcc, hC t right_mem_uIcc]
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h4 : EqOn φ (fun _ => φ ((a + b) / 2)) (Icc a b) := by
    apply EqOn.of_subset_closure (s := Ioo a b) (fun r hr => key r hr _ hm) h1 continuousOn_const
      Ioo_subset_Icc_self
    rw [closure_Ioo hab.ne]
  rw [h4 ⟨le_rfl, hab.le⟩, h4 ⟨hab.le, le_rfl⟩]

/-- What is used about `β` (extended to `ℝ`) and its inverse `X`. -/
structure Dat (c b X : ℝ → ℝ) (L : NNReal) : Prop where
  mono : StrictMono b
  zero : b 0 = 0
  lip : LipschitzWith L b
  left : ∀ x, X (b x) = x
  right : ∀ s, b (X s) = s
  cont : Continuous X
  loc : LocallyLipschitzOn (Ico 0 (b 1)) X
  pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < c x
  deriv : ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → HasDerivAt b (1 / c x) x

/-- The profile of the solution as a function of `β(x) - t`. -/
noncomputable def ww (X f g : ℝ → ℝ) (s : ℝ) : ℝ := if 0 ≤ s then g (X s) else f (-s)

def ph (b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := b p.2 - p.1

section
variable {c b X f g : ℝ → ℝ} {L : NNReal} {T : ℝ}

lemma Dat.X_Ioo (D : Dat c b X L) {s : ℝ} (hs : s ∈ Ioo 0 (b 1)) : X s ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [← D.mono.lt_iff_lt, D.zero, D.right]; exact hs.1
  · rw [← D.mono.lt_iff_lt, D.right]; exact hs.2

lemma Dat.X_Ico (D : Dat c b X L) {s : ℝ} (hs : s ∈ Ico 0 (b 1)) : X s ∈ Ico (0 : ℝ) 1 := by
  constructor
  · rw [← D.mono.le_iff_le, D.zero, D.right]; exact hs.1
  · rw [← D.mono.lt_iff_lt, D.right]; exact hs.2

lemma Dat.X_zero (D : Dat c b X L) : X 0 = 0 := by
  have := D.left 0
  rwa [D.zero] at this

lemma Dat.ph_mem (D : Dat c b X L) {p : ℝ × ℝ} (hp : p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1) :
    ph b p ∈ Ioo (-T) (b 1) := by
  have h1 := D.mono.monotone hp.2.1
  have h2 := D.mono hp.2.2
  rw [D.zero] at h1
  have h3 := hp.1.1
  have h4 := hp.1.2
  constructor <;> unfold ph <;> linarith

lemma Dat.ph_cont (D : Dat c b X L) : Continuous (ph b) :=
  (D.lip.continuous.comp continuous_snd).sub continuous_fst

lemma Dat.ph_lip (D : Dat c b X L) : LipschitzWith (L * 1 + 1) (ph b) :=
  (D.lip.comp LipschitzWith.prod_snd).sub LipschitzWith.prod_fst

lemma ww_lip0 (D : Dat c b X L) (hf : LocallyLipschitzOn (Ioo 0 T) f)
    (hg : LocallyLipschitzOn (Ioo 0 1) g) :
    LocallyLipschitzOn (Ioo (-T) (b 1) \ {0}) (ww X f g) := by
  intro s hs
  have hs0 : s ≠ 0 := hs.2
  rcases lt_or_gt_of_ne hs0 with h | h
  · have h1 : LocallyLipschitzOn (Ioo (-T) 0) (f ∘ fun s => -s) :=
      llo_comp hf (llo_of_lip (LipschitzWith.id.neg)) (fun r hr => ⟨by linarith [hr.2],
        by linarith [hr.1]⟩)
    have h2 : LocallyLipschitzOn (Ioo (-T) 0) (ww X f g) :=
      llo_congr h1 (fun r hr => by simp [ww, not_le.2 hr.2])
    obtain ⟨K, U, hU, hK⟩ := h2 ⟨hs.1.1, h⟩
    refine ⟨K, U, ?_, hK⟩
    rw [isOpen_Ioo.nhdsWithin_eq ⟨hs.1.1, h⟩] at hU
    exact mem_nhdsWithin_of_mem_nhds hU
  · have h1 : LocallyLipschitzOn (Ioo 0 (b 1)) (g ∘ X) :=
      llo_comp hg (D.loc.mono Ioo_subset_Ico_self) (fun r hr => D.X_Ioo hr)
    have h2 : LocallyLipschitzOn (Ioo 0 (b 1)) (ww X f g) :=
      llo_congr h1 (fun r hr => by simp [ww, hr.1.le])
    obtain ⟨K, U, hU, hK⟩ := h2 ⟨h, hs.1.2⟩
    refine ⟨K, U, ?_, hK⟩
    rw [isOpen_Ioo.nhdsWithin_eq ⟨h, hs.1.2⟩] at hU
    exact mem_nhdsWithin_of_mem_nhds hU

lemma ww_lip1 (D : Dat c b X L) (hT : 0 < T) (hf : LocallyLipschitzOn (Ico 0 T) f)
    (hg : LocallyLipschitzOn (Ico 0 1) g) (hfg : f 0 = g 0) :
    LocallyLipschitzOn (Ioo (-T) (b 1)) (ww X f g) := by
  have hB : 0 < b 1 := by have := D.mono (zero_lt_one' ℝ); rwa [D.zero] at this
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    have h1 : LocallyLipschitzOn (Ico 0 (b 1)) (ww X f g) :=
      llo_congr (llo_comp hg D.loc (fun r hr => D.X_Ico hr)) (fun r hr => by simp [ww, hr.1])
    have h2 : LocallyLipschitzOn (Ioc (-T) 0) (ww X f g) := by
      apply llo_congr (llo_comp hf (llo_of_lip (LipschitzWith.id.neg)) (s := Ioc (-T) 0)
        (fun r hr => ⟨show (0 : ℝ) ≤ -r by linarith [hr.2], show -r < T by linarith [hr.1]⟩))
      intro r hr
      rcases eq_or_lt_of_le hr.2 with h | h
      · simp [ww, h, D.X_zero, hfg]
      · simp [ww, not_le.2 h]
    obtain ⟨K1, U1, hU1, hK1⟩ := h1 ⟨le_rfl, hB⟩
    obtain ⟨K2, U2, hU2, hK2⟩ := h2 ⟨by linarith, le_rfl⟩
    rw [nhdsWithin_Ico_eq_nhdsGE hB] at hU1
    rw [nhdsWithin_Ioc_eq_nhdsLE (by linarith)] at hU2
    obtain ⟨d1, hd1, hd1'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hU1
    obtain ⟨d2, hd2, hd2'⟩ := (mem_nhdsLE_iff_exists_Ioc_subset).1 hU2
    refine ⟨K1 + K2, Ioo d2 d1, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hd2 hd1), ?_⟩
    have key : ∀ y ∈ Ioo d2 d1, ∀ z ∈ Ioo d2 d1, y ≤ z →
        |ww X f g z - ww X f g y| ≤ (K1 + K2) * (z - y) := by
      intro y hy z hz hyz
      have e1 : ∀ y ∈ Ioo d2 d1, ∀ z ∈ Ioo d2 d1, 0 ≤ y → y ≤ z →
          |ww X f g z - ww X f g y| ≤ K1 * (z - y) := by
        intro y hy z hz h0 hyz
        have := hK1.dist_le_mul z (hd1' ⟨h0.trans hyz, hz.2⟩) y (hd1' ⟨h0, hy.2⟩)
        rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyz)] at this
      have e2 : ∀ y ∈ Ioo d2 d1, ∀ z ∈ Ioo d2 d1, z ≤ 0 → y ≤ z →
          |ww X f g z - ww X f g y| ≤ K2 * (z - y) := by
        intro y hy z hz h0 hyz
        have := hK2.dist_le_mul z (hd2' ⟨hz.1, h0⟩) y (hd2' ⟨hy.1, hyz.trans h0⟩)
        rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyz)] at this
      have k1 := K1.coe_nonneg
      have k2 := K2.coe_nonneg
      have h00 : (0 : ℝ) ∈ Ioo d2 d1 := ⟨hd2, hd1⟩
      rcases le_total 0 y with h | h
      · have := e1 y hy z hz h hyz
        nlinarith
      · rcases le_total z 0 with h' | h'
        · have := e2 y hy z hz h' hyz
          nlinarith
        · have a1 := e1 0 h00 z hz le_rfl h'
          have a2 := e2 y hy 0 h00 le_rfl h
          have := abs_sub_le (ww X f g z) (ww X f g 0) (ww X f g y)
          nlinarith
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add]
    rcases le_total y z with hyz | hyz
    · rw [abs_sub_comm, abs_sub_comm y z, abs_of_nonneg (sub_nonneg.2 hyz)]
      exact key y hy z hz hyz
    · rw [abs_of_nonneg (sub_nonneg.2 hyz)]
      exact key z hz y hy hyz
  · obtain ⟨K, U, hU, hK⟩ := ww_lip0 D (hf.mono Ioo_subset_Ico_self) (hg.mono Ioo_subset_Ico_self)
      ⟨hs, hs0⟩
    refine ⟨K, U, ?_, hK⟩
    rw [(isOpen_Ioo.sdiff isClosed_singleton).nhdsWithin_eq ⟨hs, hs0⟩] at hU
    exact mem_nhdsWithin_of_mem_nhds hU

lemma null_ph (hb : Continuous b) {E : Set ℝ} (hE : volume E = 0) :
    ∀ᵐ p : ℝ × ℝ, ph b p ∉ E := by
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_measurable_superset_of_null hE
  have hph : Measurable (ph b) :=
    ((hb.comp continuous_snd).sub continuous_fst).measurable
  have h1 : volume ((ph b) ⁻¹' M) = 0 := by
    have h2 : MeasurableSet ((ph b) ⁻¹' M) := hph hM2
    rw [Measure.volume_eq_prod, ← (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage h2.nullMeasurableSet]
    rw [Measure.measure_prod_null (measurable_swap h2)]
    refine Eventually.of_forall fun x => ?_
    have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (b x)).measure_preimage
      hM2.nullMeasurableSet
    rw [hM3] at this
    exact this
  rw [ae_iff]
  refine measure_mono_null ?_ h1
  intro p hp
  simp only [mem_ofPred_eq, not_not] at hp
  exact hM1 hp

lemma eq_at {u : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {p : ℝ × ℝ} (hc : 0 < c p.2)
    (hb : HasDerivAt b (1 / c p.2) p.2) (hw : DifferentiableAt ℝ w (ph b p))
    (hu : ∀ᶠ q in 𝓝 p, u q = w (ph b q)) : EquationAt c u p := by
  obtain ⟨w', hw'⟩ : ∃ w', HasDerivAt w w' (ph b p) := ⟨_, hw.hasDerivAt⟩
  refine ⟨w' * (-1), w' * (1 / c p.2), ?_, ?_, by field_simp; ring⟩
  · have h1 : HasDerivAt (fun t => ph b (t, p.2)) (-1) p.1 := by
      simpa [ph] using (hasDerivAt_id p.1).const_sub (b p.2)
    have h2 := HasDerivAt.comp p.1 (h₂ := w) (h := fun t => ph b (t, p.2)) hw' h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 p.1) (𝓝 p) := by
      have : Continuous fun t : ℝ => (t, p.2) := by fun_prop
      exact this.tendsto' _ _ rfl
    exact h3.eventually hu
  · have h1 : HasDerivAt (fun x => ph b (p.1, x)) (1 / c p.2) p.2 := by
      simpa [ph] using hb.sub_const p.1
    have h2 := HasDerivAt.comp p.2 (h₂ := w) (h := fun x => ph b (p.1, x)) hw' h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : Tendsto (fun x : ℝ => (p.1, x)) (𝓝 p.2) (𝓝 p) := by
      have : Continuous fun x : ℝ => (p.1, x) := by fun_prop
      exact this.tendsto' _ _ rfl
    exact h3.eventually hu

lemma existence (D : Dat c b X L) (hT : 0 < T) {Γ : Set (ℝ × ℝ)} {V : Set ℝ} (hV : IsOpen V)
    (hVs : V ⊆ Ioo (-T) (b 1)) (hVa : ∀ᵐ s : ℝ, s ∈ Ioo (-T) (b 1) → s ∈ V)
    (hΓ : ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, p ∉ Γ ↔ ph b p ∈ V)
    (hw : LocallyLipschitzOn V (ww X f g)) (h0 : (0 : ℝ) ∈ V → f 0 = g 0) {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, p ∉ Γ → u p = ww X f g (ph b p)) :
    IsSolution T c f g Γ u := by
  have hsub : Ioo 0 T ×ˢ Ioo (0 : ℝ) 1 ⊆ Ico 0 T ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.congr (f := ww X f g ∘ ph b)
    · exact hw.continuousOn.comp D.ph_cont.continuousOn (fun p hp => (hΓ p hp.1).1 hp.2)
    · intro p hp; exact hu p hp.1 hp.2
  · apply llo_congr (f := ww X f g ∘ ph b)
    · exact llo_comp hw (llo_of_lip D.ph_lip) (fun p hp => (hΓ p (hsub hp.1)).1 hp.2)
    · intro p hp; exact hu p (hsub hp.1) hp.2
  · have h1 := null_ph D.lip.continuous (ae_iff.1 ((ae_diff volume hV hw).and hVa))
    have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → HasDerivAt b (1 / c p.2) p.2 :=
      Measure.quasiMeasurePreserving_snd.ae D.deriv
    filter_upwards [h1, h2] with p hp1 hp2 hp
    simp only [mem_ofPred_eq, not_not] at hp1
    have h3 := hp1.2 (D.ph_mem (hsub hp))
    apply eq_at (b := b) (w := ww X f g) (D.pos _ hp.2) (hp2 hp.2) (hp1.1 h3)
    have h4 : IsOpen (Ioo 0 T ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    filter_upwards [h4.mem_nhds hp, D.ph_cont.continuousAt.preimage_mem_nhds (hV.mem_nhds h3)]
      with q hq1 hq2
    exact hu q (hsub hq1) ((hΓ q (hsub hq1)).2 hq2)
  · intro x hx hxΓ
    have hx0 := D.mono.monotone hx.1
    rw [D.zero] at hx0
    rw [hu (0, x) ⟨⟨le_rfl, hT⟩, hx⟩ hxΓ]
    simp [ww, ph, hx0, D.left]
  · intro t ht htΓ
    have hp : (t, (0 : ℝ)) ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1 := ⟨ht, by simp⟩
    rw [hu _ hp htΓ]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have := h0 (by have := (hΓ _ hp).1 htΓ; simpa [ph, D.zero] using this)
      simp [ww, ph, D.zero, D.X_zero, this]
    · simp [ww, ph, D.zero, not_le.2 h]

lemma image_prod_null {F : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hF : LipschitzWith K F) {N : Set (ℝ × ℝ)}
    (hN : volume N = 0) : volume (F '' N) = 0 := by
  have h := hF.hausdorffMeasure_image_le (d := 2) zero_le_two N
  rw [hausdorffMeasure_prod_real, hN, mul_zero] at h
  simpa using h

lemma curve_deriv (D : Dat c b X L) {u : ℝ × ℝ → ℝ} {s t : ℝ}
    (hst : s + t ∈ Ioo 0 (b 1)) (h1 : DifferentiableAt ℝ u (t, X (s + t)))
    (h2 : EquationAt c u (t, X (s + t)))
    (h3 : HasDerivAt b (1 / c (X (s + t))) (X (s + t))) :
    HasDerivAt (fun r => u (r, X (s + r))) 0 t := by
  have hc := D.pos _ (D.X_Ioo hst)
  have hX : HasDerivAt X (1 / c (X (s + t)))⁻¹ (s + t) :=
    HasDerivAt.of_local_left_inverse D.cont.continuousAt h3 (by positivity)
      (Eventually.of_forall D.right)
  have hX' : HasDerivAt (fun r => X (s + r)) (1 / c (X (s + t)))⁻¹ t := by
    simpa using HasDerivAt.comp_const_add s t hX
  have hcur : HasDerivAt (fun r => (r, X (s + r))) ((1 : ℝ), (1 / c (X (s + t)))⁻¹) t :=
    (hasDerivAt_id t).prodMk hX'
  obtain ⟨ut, ux, e1, e2, e3⟩ := h2
  set A := fderiv ℝ u (t, X (s + t)) with hA
  have hu := h1.hasFDerivAt
  have f1 : HasDerivAt (fun r => u (r, X (s + t))) (A (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt t hu ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
  have f2 : HasDerivAt (fun x => u (t, x)) (A (0, 1)) (X (s + t)) :=
    HasFDerivAt.comp_hasDerivAt (X (s + t)) hu
      ((hasDerivAt_const (X (s + t)) t).prodMk (hasDerivAt_id _))
  have g1 := e1.unique f1
  have g2 := e2.unique f2
  have f3 : HasDerivAt (fun r => u (r, X (s + r))) (A (1, (1 / c (X (s + t)))⁻¹)) t :=
    HasFDerivAt.comp_hasDerivAt t hu hcur
  have g3 : A (1, (1 / c (X (s + t)))⁻¹) = 0 := by
    have : ((1 : ℝ), (1 / c (X (s + t)))⁻¹) = (1, 0) + c (X (s + t)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, ← g1, ← g2, smul_eq_mul]
    exact e3
  rwa [g3] at f3

lemma uniqueness (D : Dat c b X L) (hf : LocallyLipschitzOn (Ioo 0 T) f)
    (hg : LocallyLipschitzOn (Ioo 0 1) g) {Γ : Set (ℝ × ℝ)}
    (hΓ : ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, ph b p ≠ 0 → p ∉ Γ) {u : ℝ × ℝ → ℝ}
    (hu : IsSolution T c f g Γ u) :
    ∀ p ∈ Ioo 0 T ×ˢ Ioo (0 : ℝ) 1, ph b p ≠ 0 → u p = ww X f g (ph b p) := by
  have hsub : Ioo 0 T ×ˢ Ioo (0 : ℝ) 1 ⊆ Ico 0 T ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  have hB : 0 < b 1 := by have := D.mono (zero_lt_one' ℝ); rwa [D.zero] at this
  set O : Set (ℝ × ℝ) := (Ioo 0 T ×ˢ Ioo (0 : ℝ) 1) ∩ (ph b) ⁻¹' {0}ᶜ with hO
  have hOo : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isClosed_singleton.isOpen_compl.preimage D.ph_cont)
  have hOl : LocallyLipschitzOn O u :=
    hu.locallyLipschitzOn.mono (fun p hp => ⟨hp.1, hΓ p (hsub hp.1) hp.2⟩)
  have hOc : ContinuousOn u ((Ico 0 T ×ˢ Ico (0 : ℝ) 1) ∩ (ph b) ⁻¹' {0}ᶜ) :=
    hu.continuousOn.mono (fun p hp => ⟨hp.1, hΓ p hp.1 hp.2⟩)
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → HasDerivAt b (1 / c p.2) p.2 :=
    Measure.quasiMeasurePreserving_snd.ae D.deriv
  have h3 : ∀ᵐ p : ℝ × ℝ, p ∈ O → (DifferentiableAt ℝ u p ∧ EquationAt c u p ∧
      HasDerivAt b (1 / c p.2) p.2) := by
    filter_upwards [h2, ae_diff volume hOo hOl, hu.equation] with p a1 a2 a3 hp
    exact ⟨a2 hp, a3 hp.1, a1 hp.1.2⟩
  have hΨ : LipschitzWith (max (L * 1 + 1) 1) (fun p : ℝ × ℝ => (ph b p, p.1)) :=
    D.ph_lip.prodMk LipschitzWith.prod_fst
  have h4 := image_prod_null hΨ (ae_iff.1 h3)
  set N := (fun p : ℝ × ℝ => (ph b p, p.1)) ''
    {p | ¬ (p ∈ O → (DifferentiableAt ℝ u p ∧ EquationAt c u p ∧
      HasDerivAt b (1 / c p.2) p.2))} with hN
  have h5 : ∀ᵐ q : ℝ × ℝ, q ∉ N := by
    rw [ae_iff]; simpa using h4
  rw [Measure.volume_eq_prod] at h5
  have h6 := Measure.ae_ae_of_ae_prod h5
  have hgood : ∀ s, (∀ᵐ t : ℝ, (s, t) ∉ N) → s ≠ 0 → ∀ t, 0 < t → t < T → 0 < s + t →
      s + t < b 1 → u (t, X (s + t)) = ww X f g s := by
    intro s hs hs0 t ht0 htT hst hstB
    have hlt : max 0 (-s) < t := max_lt ht0 (by linarith)
    have ha0 : 0 ≤ max 0 (-s) := le_max_left _ _
    have ha1 : 0 ≤ s + max 0 (-s) := by linarith [le_max_right 0 (-s)]
    have hcu : Continuous (fun r : ℝ => (r, X (s + r))) :=
      continuous_id.prodMk (D.cont.comp (continuous_const.add continuous_id))
    have hphr : ∀ r, ph b (r, X (s + r)) = s := by
      intro r; simp [ph, D.right]
    have hin : ∀ r ∈ Ioo (max 0 (-s)) t, (r, X (s + r)) ∈ O := by
      intro r hr
      have hr1 := (le_max_left 0 (-s)).trans_lt hr.1
      have hr2 := (le_max_right 0 (-s)).trans_lt hr.1
      refine ⟨⟨⟨hr1, hr.2.trans htT⟩, D.X_Ioo ⟨by linarith, by linarith [hr.2]⟩⟩, ?_⟩
      simp only [mem_preimage, hphr]; exact hs0
    have hc := const_seg (φ := fun r => u (r, X (s + r))) hlt ?_ ?_ ?_
    · rw [← hc]
      rcases lt_or_gt_of_ne hs0 with h | h
      · have e : max 0 (-s) = -s := max_eq_right (by linarith)
        have e' : s + -s = 0 := by ring
        simp only [e, e', D.X_zero]
        have hp : (-s, (0 : ℝ)) ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1 :=
          ⟨⟨by linarith, by linarith⟩, by simp⟩
        rw [hu.boundary (-s) hp.1 (hΓ _ hp (by simpa [ph, D.zero] using hs0))]
        simp [ww, not_le.2 h]
      · have e : max 0 (-s) = 0 := max_eq_left (by linarith)
        simp only [e, add_zero]
        have hx : X s ∈ Ico (0 : ℝ) 1 := D.X_Ico ⟨h.le, by linarith⟩
        rw [hu.initial (X s) hx (hΓ _ ⟨⟨le_rfl, ht0.trans htT⟩, hx⟩ (by
          simpa [ph, D.right] using hs0))]
        simp [ww, h.le]
    · apply hOc.comp hcu.continuousOn
      intro r hr
      refine ⟨⟨⟨ha0.trans hr.1, hr.2.trans_lt htT⟩, D.X_Ico ⟨by linarith [hr.1], by
        linarith [hr.2]⟩⟩, ?_⟩
      simp only [mem_preimage, hphr]; exact hs0
    · have hXl : LocallyLipschitzOn (Ioo (max 0 (-s)) t) (fun r => X (s + r)) := by
        apply llo_comp (g := X) (f := fun r => s + r) (t := Ico 0 (b 1)) D.loc
          (llo_of_lip ((LipschitzWith.const s).add LipschitzWith.id))
        intro r hr
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hcl : LocallyLipschitzOn (Ioo (max 0 (-s)) t) (fun r : ℝ => (r, X (s + r))) := by
        intro r hr
        obtain ⟨K, U, hU, hK⟩ := hXl hr
        exact ⟨max 1 K, U, hU, (LipschitzWith.id.lipschitzOnWith).prodMk hK⟩
      exact llo_comp hOl hcl hin
    · filter_upwards [hs] with r hr hr'
      have hp := hin r hr'
      have h7 : (DifferentiableAt ℝ u (r, X (s + r)) ∧ EquationAt c u (r, X (s + r)) ∧
          HasDerivAt b (1 / c (X (s + r))) (X (s + r))) := by
        by_contra hcon
        apply hr
        refine ⟨(r, X (s + r)), ?_, by simp [hphr]⟩
        simp only [mem_ofPred_eq, Classical.not_imp]
        exact ⟨hp, hcon⟩
      refine curve_deriv D ⟨?_, ?_⟩ h7.1 h7.2.1 h7.2.2
      · linarith [hr'.1]
      · linarith [hr'.2]
  -- density
  intro p hp hp0
  obtain ⟨t, x⟩ := p
  set s := ph b (t, x) with hs
  have hx : X (s + t) = x := by simp [hs, ph, D.left]
  have hsm := D.ph_mem (hsub hp)
  have hd := Measure.dense_of_ae h6
  have hne : (𝓝[{s | ∀ᵐ t : ℝ, (s, t) ∉ N}] s).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hd s)
  have t1 : Tendsto (fun r => u (t, X (r + t))) (𝓝 s) (𝓝 (u (t, x))) := by
    have c1 : ContinuousAt u (t, x) :=
      (hOl.continuousOn).continuousAt (hOo.mem_nhds ⟨hp, hp0⟩)
    have c2 : Continuous (fun r => (t, X (r + t))) :=
      continuous_const.prodMk (D.cont.comp (continuous_id.add continuous_const))
    exact c1.tendsto.comp (c2.tendsto' _ _ (by rw [hx]))
  have t2 : Tendsto (ww X f g) (𝓝 s) (𝓝 (ww X f g s)) :=
    (ww_lip0 D hf hg).continuousOn.continuousAt
      ((isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨hsm, hp0⟩)
  have hst : s + t ∈ Ioo 0 (b 1) := by
    have h7 := D.mono hp.2.1
    have h8 := D.mono hp.2.2
    rw [D.zero] at h7
    have : s + t = b x := by simp [hs, ph]
    rw [this]; exact ⟨h7, h8⟩
  refine tendsto_nhds_unique_of_eventuallyEq (t1.mono_left nhdsWithin_le_nhds)
    (t2.mono_left nhdsWithin_le_nhds) (l := 𝓝[{s | ∀ᵐ t : ℝ, (s, t) ∉ N}] s) ?_
  have hcs : Continuous (fun r : ℝ => r + t) := continuous_id.add continuous_const
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp0),
    nhdsWithin_le_nhds (hcs.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hst))]
    with r r1 r2 r3
  exact hgood r r1 r2 t hp.1.1 hp.1.2 r3.1 r3.2

lemma uniqueness' (D : Dat c b X L) (hf : LocallyLipschitzOn (Ioo 0 T) f)
    (hg : LocallyLipschitzOn (Ioo 0 1) g) {Γ : Set (ℝ × ℝ)}
    (hΓ : ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, ph b p ≠ 0 → p ∉ Γ) {u : ℝ × ℝ → ℝ}
    (hu : IsSolution T c f g Γ u) :
    ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, ph b p ≠ 0 → u p = ww X f g (ph b p) := by
  intro p hp hp0
  obtain ⟨t, x⟩ := p
  rcases eq_or_lt_of_le hp.1.1 with h | h
  · simp only at h
    subst h
    have hx0 := D.mono.monotone hp.2.1
    rw [D.zero] at hx0
    rw [hu.initial x hp.2 (hΓ _ hp hp0)]
    simp only at hx0
    simp [ww, ph, hx0, D.left]
  · rcases eq_or_lt_of_le hp.2.1 with h' | h'
    · simp only at h h'
      subst h'
      rw [hu.boundary t hp.1 (hΓ _ hp hp0)]
      simp [ww, ph, D.zero, not_le.2 h]
    · exact uniqueness D hf hg hΓ hu _ ⟨⟨h, hp.1.2⟩, ⟨h', hp.2.2⟩⟩ hp0

lemma formula_eq (D : Dat c b X L) (hβ : EqOn b (beta c) (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1) : formula c f g p = ww X f g (ph b p) := by
  have hb := hβ (Ico_subset_Icc_self hp.2)
  unfold formula ww ph
  rw [← hb]
  by_cases h : p.1 ≤ b p.2
  · have hs : b p.2 - p.1 ∈ Ico 0 (b 1) := ⟨by linarith, by linarith [hp.1.1, D.mono hp.2.2]⟩
    have hX := D.X_Ico hs
    have hex : ∃ a ∈ Ico (0 : ℝ) 1, beta c a = b p.2 - p.1 :=
      ⟨_, hX, by rw [← hβ (Ico_subset_Icc_self hX), D.right]⟩
    have e1 := Function.invFunOn_mem hex
    have e2 := Function.invFunOn_eq hex
    rw [← hβ (Ico_subset_Icc_self e1)] at e2
    rw [if_pos h, if_pos hs.1]
    congr 1
    exact D.mono.injective (by rw [e2, D.right])
  · rw [if_neg h, if_neg (by linarith)]
    congr 1; ring

end
end OMA.P_mo_405249_c2

open MeasureTheory Set Filter Topology OMA.S_mo_405249_c2 OMA.P_mo_405249_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_405249_c2.main := by
  intro ε T c hε hT hc h
  have hI := integrable_one_div hε hT hc h
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := exists_inv hε hT hc h hI
  obtain ⟨L, hL⟩ := bb_lip hε hc hI
  have D : Dat c (bb c) X L :=
    ⟨bb_strictMono hε hc hI, bb_zero, hL, x1, x2, x4, x5, fun x hx => hε.trans (hc x hx),
      bb_ae_deriv hI⟩
  have hβ : EqOn (bb c) (beta c) (Icc 0 1) := fun x hx => bb_eq hx
  have hcurve : ∀ p ∈ Ico 0 T ×ˢ Ico (0 : ℝ) 1, (p.1 = beta c p.2 ↔ ph (bb c) p = 0) := by
    intro p hp
    rw [← hβ (Ico_subset_Icc_self hp.2), ph, sub_eq_zero, eq_comm]
  have hsub : Ioo 0 T ×ˢ Ioo (0 : ℝ) 1 ⊆ Ico 0 T ×ˢ Ico (0 : ℝ) 1 :=
    prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hI
  · exact hL.continuous.continuousOn.congr hβ.symm
  · exact (D.mono.strictMonoOn _).congr hβ
  · intro f g hf hg u
    constructor
    · intro hu p hp hne
      rw [formula_eq D hβ hp]
      exact uniqueness' D hf hg (fun q hq hq0 hcon => hq0 ((hcurve q hq).1 hcon)) hu p hp
        (fun hcon => hne ((hcurve p hp).2 hcon))
    · intro hu
      apply existence D hT (V := Ioo (-T) (bb c 1) \ {0}) (isOpen_Ioo.sdiff isClosed_singleton)
        sdiff_subset
      · have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
        filter_upwards [h0] with r hr hr' using ⟨hr', hr⟩
      · intro p hp
        constructor
        · intro hcon
          exact ⟨D.ph_mem hp, fun h' => hcon ((hcurve p hp).2 h')⟩
        · intro h' hcon
          exact h'.2 ((hcurve p hp).1 hcon)
      · exact ww_lip0 D hf hg
      · intro h0; exact absurd rfl h0.2
      · intro p hp hpΓ
        rw [← formula_eq D hβ hp]
        exact hu p hp hpΓ
  · intro f g hf hg hfg u
    have hw := ww_lip1 D hT hf hg hfg
    constructor
    · intro hu p hp
      rw [formula_eq D hβ hp]
      have key := uniqueness' D (hf.mono Ioo_subset_Ico_self) (hg.mono Ioo_subset_Ico_self)
        (fun q hq hq0 hcon => hcon) hu
      by_cases hne : ph (bb c) p = 0
      · -- approach the point of the curve along `x' > x`
        obtain ⟨t, x⟩ := p
        have hlt : x < 1 := hp.2.2
        have hsubx : Ioo x 1 ⊆ Ico 0 1 := fun y hy => ⟨hp.2.1.trans hy.1.le, hy.2⟩
        have hmap : MapsTo (fun y : ℝ => (t, y)) (Ico x 1) ((Ico 0 T ×ˢ Ico (0 : ℝ) 1) \ ∅) :=
          fun y hy => ⟨⟨hp.1, hp.2.1.trans hy.1, hy.2⟩, fun h => h⟩
        have hct : Continuous (fun y : ℝ => (t, y)) := by fun_prop
        have c1 : ContinuousOn (fun y => u (t, y)) (Ico x 1) :=
          hu.continuousOn.comp hct.continuousOn hmap
        have c2 : ContinuousOn (fun y => ww X f g (ph (bb c) (t, y))) (Ico x 1) :=
          hw.continuousOn.comp (D.ph_cont.comp hct).continuousOn
            (fun y hy => D.ph_mem (hmap hy).1)
        have heq : EqOn (fun y => u (t, y)) (fun y => ww X f g (ph (bb c) (t, y))) (Ico x 1) := by
          apply EqOn.of_subset_closure (s := Ioo x 1) _ c1 c2 Ioo_subset_Ico_self
          · rw [closure_Ioo hlt.ne]; exact Ico_subset_Icc_self
          · intro y hy
            apply key (t, y) ⟨hp.1, hsubx hy⟩
            have := D.mono hy.1
            simp only [ph] at hne ⊢
            linarith
        exact heq ⟨le_rfl, hlt⟩
      · exact key p hp hne
    · intro hu
      apply existence D hT (V := Ioo (-T) (bb c 1)) isOpen_Ioo subset_rfl
        (Eventually.of_forall fun _ h => h) _ hw (fun _ => hfg)
      · intro p hp _
        rw [← formula_eq D hβ hp]
        exact hu p hp
      · intro p hp
        exact ⟨fun _ => D.ph_mem hp, fun _ h => h⟩
  · intro f g hcc hf hg p hp hne
    have hp0 : ph (bb c) p ≠ 0 := fun hcon => hne ((hcurve p (hsub hp)).2 hcon)
    have hbd := bb_deriv hε hc hI hcc hp.2
    have hm := D.ph_mem (hsub hp)
    apply eq_at (b := bb c) (w := ww X f g) (D.pos _ hp.2) hbd
    · rcases lt_or_gt_of_ne hp0 with h' | h'
      · have e1 : DifferentiableAt ℝ f (-(ph (bb c) p)) :=
          (hf _ ⟨by linarith, by linarith [hm.1]⟩).differentiableAt
            (Ioo_mem_nhds (by linarith) (by linarith [hm.1]))
        have e2 : DifferentiableAt ℝ (fun s => f (-s)) (ph (bb c) p) :=
          DifferentiableAt.comp (g := f) (f := fun s : ℝ => -s) _ e1 differentiableAt_id.neg
        apply e2.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h'] with s hs
        simp [ww, not_le.2 hs]
      · have hs : ph (bb c) p ∈ Ioo 0 (bb c 1) := ⟨h', hm.2⟩
        have hX := D.X_Ioo hs
        have e1 : DifferentiableAt ℝ g (X (ph (bb c) p)) :=
          (hg _ hX).differentiableAt (Ioo_mem_nhds hX.1 hX.2)
        have hcp := D.pos _ hX
        have e3 : HasDerivAt X (1 / c (X (ph (bb c) p)))⁻¹ (ph (bb c) p) :=
          HasDerivAt.of_local_left_inverse x4.continuousAt (bb_deriv hε hc hI hcc hX)
            (by positivity) (Eventually.of_forall x2)
        have e2 : DifferentiableAt ℝ (fun s => g (X s)) (ph (bb c) p) :=
          DifferentiableAt.comp (g := g) (f := X) _ e1 e3.differentiableAt
        apply e2.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h'] with s hs
        simp [ww, hs.le]
    · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
      exact formula_eq D hβ (hsub hq)
