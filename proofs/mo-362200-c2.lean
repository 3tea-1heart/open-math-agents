import OMAStatements.S_mo_362200_c2

namespace OMA.P_mo_362200_c2

open MeasureTheory Set Filter Topology ENNReal OMA.S_mo_362200_c2

lemma mvt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g g' : ℝ → F) (h : ℝ → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (g' t) (Ici t) t) (hh : Continuous h)
    (hb : ∀ t ∈ Ico 0 T, ‖g' t‖ ≤ h t) : ‖g T - g 0‖ ≤ ∫ t in (0:ℝ)..T, h t := by
  have hB : ∀ t, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, h u) (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => g t - g 0) (f' := g')
    (B := fun s => ∫ u in (0:ℝ)..s, h u) (B' := h) (a := 0) (b := T)
    (hg.sub continuousOn_const) (fun t ht => (hd t ht).sub_const _) (by simp) hB hb ⟨hT, le_rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma curve (w : E → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 < w x) (c : ℝ → E)
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ t, 0 ≤ H t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, H t = w (c t) * ‖derivWithin c (Icc 0 1) t‖) ∧
      ∫ t in (0:ℝ)..1, w (c t) * ‖derivWithin c (Icc 0 1) t‖ = ∫ t in (0:ℝ)..1, H t := by
  have h1 : ContinuousOn (fun t => w (c t) * ‖derivWithin c (Icc 0 1) t‖) (Icc 0 1) :=
    (hw.comp_continuousOn hc.continuousOn).mul
      (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have key : ∀ t ∈ Icc (0:ℝ) 1, IccExtend (zero_le_one' ℝ)
      ((Icc (0:ℝ) 1).domRestrict (fun t => w (c t) * ‖derivWithin c (Icc 0 1) t‖)) t
      = w (c t) * ‖derivWithin c (Icc 0 1) t‖ := by
    intro t ht
    rw [IccExtend_of_mem _ _ ht]; rfl
  refine ⟨IccExtend (zero_le_one' ℝ)
      ((Icc (0:ℝ) 1).domRestrict (fun t => w (c t) * ‖derivWithin c (Icc 0 1) t‖)),
      (continuousOn_iff_continuous_domRestrict.1 h1).Icc_extend', ?_, key, ?_⟩
  · intro t
    simp only [IccExtend, Function.comp, domRestrict_apply]
    exact mul_nonneg (hw0 _).le (norm_nonneg _)
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (key t ht).symm

lemma curve_deriv (c : ℝ → E) (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt c (derivWithin c (Icc 0 1) t) (Ici t) t :=
  ((hc.differentiableOn one_ne_zero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

lemma line_mem (v : E → ℝ) (r : ℝ) (x y : E) :
    (∫ t in (0 : ℝ)..1, v (x + t • (y - x)) ^ r * ‖y - x‖) ∈
    {l : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    l = ∫ t in (0 : ℝ)..1, v (c t) ^ r * ‖derivWithin c (Icc 0 1) t‖} := by
  refine ⟨fun t => x + t • (y - x), ?_, by simp, by simp, ?_⟩
  · exact ContDiff.contDiffOn (by fun_prop)
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simp only
    rw [this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

/-- Lower bound for `rho`. -/
lemma rho_lower (v : E → ℝ) (r : ℝ) (hw : Continuous fun x => v x ^ r) (hw0 : ∀ x, 0 < v x ^ r)
    (x y : E) (R m : ℝ) (hR : 0 < R) (hm : 0 ≤ m) (hb : ∀ z, ‖z - x‖ < R → m ≤ v z ^ r) :
    m * min ‖y - x‖ R ≤ rho v r x y := by
  refine le_csInf ⟨_, line_mem v r x y⟩ ?_
  rintro l ⟨c, hc, h0, h1, rfl⟩
  obtain ⟨H, hH, hH0, hHe, hHi⟩ := curve (fun x => v x ^ r) hw hw0 c hc
  rw [hHi]
  have hT : ∃ T ∈ Icc (0:ℝ) 1, (∀ t ∈ Ico 0 T, ‖c t - x‖ < R) ∧ min ‖y - x‖ R ≤ ‖c T - x‖ := by
    by_cases hex : ∃ t ∈ Icc (0:ℝ) 1, R ≤ ‖c t - x‖
    · have hcl : IsClosed (Icc (0:ℝ) 1 ∩ {t | R ≤ ‖c t - x‖}) :=
        ((hc.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hcp : IsCompact (Icc (0:ℝ) 1 ∩ {t | R ≤ ‖c t - x‖}) :=
        isCompact_Icc.of_isClosed_subset hcl inter_subset_left
      obtain ⟨T, hTm, hTl⟩ := hcp.exists_isLeast (by obtain ⟨t, h, h'⟩ := hex; exact ⟨t, h, h'⟩)
      refine ⟨T, hTm.1, fun t ht => ?_, (min_le_right _ _).trans hTm.2⟩
      by_contra hcon
      have := hTl ⟨⟨ht.1, ht.2.le.trans hTm.1.2⟩, not_lt.1 hcon⟩
      exact absurd ht.2 (not_lt.2 this)
    · push Not at hex
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun t ht => hex t ⟨ht.1, ht.2.le⟩, by
        rw [h1]; exact min_le_left _ _⟩
  obtain ⟨T, hT, hin, hout⟩ := hT
  have h2 := mvt (fun t => m • c t) (fun t => m • derivWithin c (Icc 0 1) t) H T hT.1
    ((hc.continuousOn.mono (Icc_subset_Icc_right hT.2)).const_smul m)
    (fun t ht => (curve_deriv c hc t ⟨ht.1, ht.2.trans_le hT.2⟩).const_smul m) hH
    (fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg hm, hHe t ⟨ht.1, ht.2.le.trans hT.2⟩]
      exact mul_le_mul_of_nonneg_right (hb _ (hin t ht)) (norm_nonneg _))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm, h0] at h2
  have h3 : ∫ t in (0:ℝ)..T, H t ≤ ∫ t in (0:ℝ)..1, H t :=
    intervalIntegral.integral_mono_interval le_rfl hT.1 hT.2 (ae_of_all _ hH0)
      (hH.intervalIntegrable _ _)
  exact (mul_le_mul_of_nonneg_left hout hm).trans (h2.trans h3)

/-- Upper bound for `rho`. -/
lemma rho_upper (v : E → ℝ) (r : ℝ) (hw : Continuous fun x => v x ^ r) (hw0 : ∀ x, 0 < v x ^ r)
    (x y : E) (M : ℝ) (hb : ∀ z, ‖z - x‖ ≤ ‖y - x‖ → v z ^ r ≤ M) :
    rho v r x y ≤ M * ‖y - x‖ := by
  refine (csInf_le ⟨0, ?_⟩ (line_mem v r x y)).trans ?_
  · rintro l ⟨c, hc, h0, h1, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one
      fun t _ => mul_nonneg (hw0 _).le (norm_nonneg _)
  · have hcont : Continuous fun t : ℝ => v (x + t • (y - x)) ^ r * ‖y - x‖ :=
      (hw.comp (by fun_prop : Continuous fun t : ℝ => x + t • (y - x))).mul continuous_const
    calc _ ≤ ∫ t in (0:ℝ)..1, M * ‖y - x‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun t ht => ?_
          refine mul_le_mul_of_nonneg_right (hb _ ?_) (norm_nonneg _)
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ = _ := by simp

lemma ratio_tendsto (v : E → ℝ) (r : ℝ) (hw : Continuous fun x => v x ^ r)
    (hw0 : ∀ x, 0 < v x ^ r) (x : E) :
    Tendsto (fun y => rho v r x y / ‖x - y‖) (𝓝[≠] x) (𝓝 (v x ^ r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set η' := min (η / 2) (v x ^ r) with hη'
  have hη0 : 0 < η' := lt_min (by linarith) (hw0 x)
  obtain ⟨R, hR, hball⟩ := Metric.continuous_iff.1 hw x η' hη0
  refine ⟨R, hR, fun {y} hy hd => ?_⟩
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
  have hd' : ‖y - x‖ < R := by rwa [dist_eq_norm] at hd
  have hz : ∀ z, ‖z - x‖ < R → |v z ^ r - v x ^ r| < η' := fun z hz => by
    have := hball z (by rwa [dist_eq_norm]); rwa [Real.dist_eq] at this
  have hlo := rho_lower v r hw hw0 x y R (v x ^ r - η') hR (sub_nonneg.2 (min_le_right _ _))
    (fun z h => by have := (abs_lt.1 (hz z h)).1; linarith)
  have hup := rho_upper v r hw hw0 x y (v x ^ r + η')
    (fun z h => by have := (abs_lt.1 (hz z (h.trans_lt hd'))).2; linarith)
  rw [min_eq_left hd'.le, norm_sub_rev] at hlo
  rw [norm_sub_rev] at hup
  have h1 := (le_div_iff₀ hpos).2 hlo
  have h2 := (div_le_iff₀ hpos).2 hup
  have h3 : η' ≤ η / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma rho_pos (v : E → ℝ) (r a : ℝ) (hw : Continuous fun x => v x ^ r) (ha : 0 < a)
    (hw0 : ∀ x, a ≤ v x ^ r) (x y : E) (hxy : x ≠ y) : 0 < rho v r x y := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  have := rho_lower v r hw (fun x => ha.trans_le (hw0 x)) x y ‖y - x‖ a hpos ha.le (fun z _ => hw0 z)
  rw [min_self] at this
  exact (mul_pos ha hpos).trans_le this

/-- The supremum over small punctured balls converges to the upper limit. -/
lemma sup_tendsto (q : E → ℝ) (x : E) (L : ℝ)
    (h1 : ∀ a, L < a → ∀ᶠ y in 𝓝[≠] x, q y ≤ a)
    (h2 : ∀ a, 0 ≤ a → a < L → ∃ᶠ y in 𝓝[≠] x, a ≤ q y) :
    Tendsto (fun ε : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε), ENNReal.ofReal (q y))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hbt : b ≠ ∞ := (hb.trans_le le_top).ne
    have hb' : b.toReal < L := (ENNReal.lt_ofReal_iff_toReal_lt hbt).1 hb
    obtain ⟨a, ha1, ha2⟩ := exists_between hb'
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg.trans ha1.le
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have hev : ∀ᶠ y in 𝓝[≠] x, 0 < ‖x - y‖ ∧ ‖x - y‖ < ε := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)]
        with y hy hy'
      refine ⟨norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy)), ?_⟩
      rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hy'
    obtain ⟨y, hy, hy'⟩ := ((h2 a ha0 ha2).and_eventually hev).exists
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε) =>
      ENNReal.ofReal (q y)) y hy')
    exact (ENNReal.lt_ofReal_iff_toReal_lt hbt).2 (ha1.trans_le hy)
  · intro b hb
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have hbt : b' ≠ ∞ := (hb2.trans_le le_top).ne
    have hLb : L < b'.toReal := by
      by_contra hcon
      refine absurd hb1 (not_lt.2 ?_)
      rw [← ENNReal.ofReal_toReal hbt]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 hcon)
    have := h1 _ hLb
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, hball⟩ := this
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine lt_of_le_of_lt (iSup₂_le fun y hy => ?_) hb2
    refine ENNReal.ofReal_le_of_le_toReal (hball (y := y) ?_ ?_)
    · rw [dist_comm, dist_eq_norm]; exact hy.2.trans hε.2
    · rintro rfl
      simp at hy

lemma formula4 (v : E → ℝ) (r a : ℝ) (hw : Continuous fun x => v x ^ r) (ha : 0 < a)
    (hw0 : ∀ x, a ≤ v x ^ r) (f : E → ℝ) (hf : Differentiable ℝ f) (x : E) :
    Tendsto
      (fun ε : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε),
        ENNReal.ofReal (|f x - f y| / rho v r x y))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r))) := by
  have hwp : ∀ x, 0 < v x ^ r := fun x => ha.trans_le (hw0 x)
  have hrat := ratio_tendsto v r hw hwp x
  apply sup_tendsto
  · intro b hb
    have hb' : ‖fderiv ℝ f x‖ < b * v x ^ r := (div_lt_iff₀ (hwp x)).1 hb
    have hb0 : 0 < b := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (hwp x).le) hb
    obtain ⟨K, hK1, hK2⟩ := exists_between hb'
    have e1 : ∀ᶠ y in 𝓝[≠] x, K < b * (rho v r x y / ‖x - y‖) :=
      (hrat.const_mul b).eventually (lt_mem_nhds hK2)
    have e2 : ∀ᶠ y in 𝓝[≠] x, ‖f y - f x - fderiv ℝ f x (y - x)‖
        ≤ (K - ‖fderiv ℝ f x‖) * ‖y - x‖ :=
      mem_nhdsWithin_of_mem_nhds ((hf x).hasFDerivAt.isLittleO.def (sub_pos.2 hK1))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with y h1 h2 hy
    have hxy : x ≠ y := Ne.symm hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [div_le_iff₀ (rho_pos v r a hw ha hw0 x y hxy)]
    have h3 : K * ‖x - y‖ < b * rho v r x y := by
      rwa [← mul_div_assoc, lt_div_iff₀ hpos] at h1
    have h4 := (fderiv ℝ f x).le_opNorm (y - x)
    have h5 : |f x - f y| ≤ K * ‖y - x‖ := by
      rw [abs_sub_comm, ← Real.norm_eq_abs]
      have := norm_add_le (f y - f x - fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x))
      rw [sub_add_cancel] at this
      linarith
    rw [norm_sub_rev] at h5
    linarith
  · intro b hb0 hb
    have hb' : b * v x ^ r < ‖fderiv ℝ f x‖ := (lt_div_iff₀ (hwp x)).1 hb
    have hbw : 0 ≤ b * v x ^ r := mul_nonneg hb0 (hwp x).le
    obtain ⟨K, hK1, hK2⟩ := exists_between hb'
    obtain ⟨K', hK3, hK4⟩ := exists_between hK2
    obtain ⟨u, hu1, hu2⟩ := (fderiv ℝ f x).exists_lt_apply_of_lt_opNorm hK4
    have hK' : 0 < K' := by linarith
    have hu0 : 0 < ‖u‖ := by
      rw [norm_pos_iff]; rintro rfl
      simp at hu2; linarith
    have hline : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => x + t • u := by fun_prop
        have h := this.tendsto 0
        simp only [zero_smul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, smul_eq_zero, not_or]
        exact ⟨ht.ne', norm_pos_iff.1 hu0⟩
    refine hline.frequently (Eventually.frequently ?_)
    have e1 : ∀ᶠ y in 𝓝[≠] x, b * (rho v r x y / ‖x - y‖) < K :=
      (hrat.const_mul b).eventually (gt_mem_nhds hK1)
    have e2 : ∀ᶠ y in 𝓝[≠] x, ‖f y - f x - fderiv ℝ f x (y - x)‖
        ≤ (K' - K) * ‖y - x‖ :=
      mem_nhdsWithin_of_mem_nhds ((hf x).hasFDerivAt.isLittleO.def (sub_pos.2 hK3))
    filter_upwards [hline.eventually e1, hline.eventually e2,
      hline.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with t h1 h2 hy ht
    have ht : 0 < t := ht
    set y := x + t • u with hydef
    have hxy : x ≠ y := Ne.symm hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [le_div_iff₀ (rho_pos v r a hw ha hw0 x y hxy)]
    have h3 : b * rho v r x y < K * ‖x - y‖ := by
      rwa [← mul_div_assoc, div_lt_iff₀ hpos] at h1
    have hyx : y - x = t • u := by simp [hydef]
    have h6 : ‖y - x‖ = t * ‖u‖ := by rw [hyx, norm_smul, Real.norm_of_nonneg ht.le]
    have h4 : K' * ‖y - x‖ ≤ ‖fderiv ℝ f x (y - x)‖ := by
      rw [h6, hyx, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
      have : K' * ‖u‖ ≤ K' := mul_le_of_le_one_right hK'.le hu1.le
      nlinarith
    have h5 := norm_sub_norm_le (fderiv ℝ f x (y - x)) (f y - f x)
    rw [norm_sub_rev (fderiv ℝ f x (y - x)), Real.norm_eq_abs (f y - f x), abs_sub_comm] at h5
    rw [norm_sub_rev] at h3
    linarith

lemma sup_deriv_ge (v : E → ℝ) (r a : ℝ) (hw : Continuous fun x => v x ^ r) (ha : 0 < a)
    (hw0 : ∀ x, a ≤ v x ^ r) (f : E → ℝ) (hf : Differentiable ℝ f) :
    lipSeminorm (rho v r) f ≤ ⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r) := by
  have hwp : ∀ x, 0 < v x ^ r := fun x => ha.trans_le (hw0 x)
  by_cases hS : (⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)) = ∞
  · rw [hS]; exact le_top
  set s := (⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hD : ∀ z, ‖fderiv ℝ f z‖ ≤ s * v z ^ r := fun z => by
    rw [← div_le_iff₀ (hwp z)]
    exact (ENNReal.ofReal_le_iff_le_toReal hS).1
      (le_iSup (fun x : E => ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)) z)
  refine iSup_le fun x => iSup₂_le fun y hxy => ?_
  rw [ENNReal.ofReal_le_iff_le_toReal hS, ← hs, div_le_iff₀ (rho_pos v r a hw ha hw0 x y hxy)]
  have main : ∀ l ∈ {l : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
      l = ∫ t in (0 : ℝ)..1, v (c t) ^ r * ‖derivWithin c (Icc 0 1) t‖}, |f x - f y| ≤ s * l := by
    rintro l ⟨c, hc, h0, h1, rfl⟩
    obtain ⟨H, hH, hH0, hHe, hHi⟩ := curve (fun x => v x ^ r) hw hwp c hc
    rw [hHi, ← intervalIntegral.integral_const_mul]
    have := mvt (fun t => f (c t)) (fun t => fderiv ℝ f (c t) (derivWithin c (Icc 0 1) t))
      (fun t => s * H t) 1 zero_le_one (hf.continuous.comp_continuousOn hc.continuousOn)
      (fun t ht => (hf (c t)).hasFDerivAt.comp_hasDerivWithinAt t (curve_deriv c hc t ht))
      (hH.const_mul s) (fun t ht => by
        rw [hHe t ⟨ht.1, ht.2.le⟩, ← mul_assoc]
        exact ((fderiv ℝ f (c t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
    simp only [h0, h1] at this
    rwa [Real.norm_eq_abs, abs_sub_comm] at this
  rcases hs0.eq_or_lt with h | h
  · have := main _ (line_mem v r x y)
    rw [← h] at this ⊢
    simpa using this
  · rw [← div_le_iff₀' h]
    exact le_csInf ⟨_, line_mem v r x y⟩ fun l hl => (div_le_iff₀' h).2 (main l hl)

end OMA.P_mo_362200_c2

open OMA.P_mo_362200_c2 OMA.S_mo_362200_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_362200_c2.main := by
  intro E _ _ _ _ _ v r μ _ f hv hv0 hinf hr _ _ _ hf
  have hw : Continuous fun x => v x ^ r := hv.rpow_const fun x => Or.inl (hv0 x).ne'
  have ha : 0 < (⨅ x, v x) ^ r := Real.rpow_pos_of_pos hinf r
  have hw0 : ∀ x, (⨅ x, v x) ^ r ≤ v x ^ r := fun x =>
    Real.rpow_le_rpow hinf.le (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact (hv0 z).le⟩ x) hr.le
  have h4 := formula4 v r _ hw ha hw0 f hf
  refine ⟨?_, h4, ?_⟩
  · rw [lipNorm, add_comm]
    congr 1
    refine le_antisymm (sup_deriv_ge v r _ hw ha hw0 f hf) (iSup_le fun x => ?_)
    refine le_of_tendsto (h4 x) (Eventually.of_forall fun ε => iSup₂_le fun y hy => ?_)
    have hxy : x ≠ y := sub_ne_zero.1 (norm_pos_iff.1 hy.1)
    exact le_iSup_of_le x (le_iSup₂_of_le y hxy le_rfl)
  · intro _ x
    have hrat := ratio_tendsto v r hw (fun x => ha.trans_le (hw0 x)) x
    have : (𝓝[≠] x).NeBot := Module.punctured_nhds_neBot ℝ E x
    exact sup_tendsto _ x _ (fun a h => (hrat.eventually (gt_mem_nhds h)).mono fun _ h => h.le)
      (fun a _ h => ((hrat.eventually (lt_mem_nhds h)).mono fun _ h => h.le).frequently)
