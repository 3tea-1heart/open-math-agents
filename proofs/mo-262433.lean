import OMAStatements.S_mo_262433

section
open OMA.S_mo_262433 Real Set MeasureTheory Filter Metric
open scoped Topology NNReal Manifold

theorem dissipation : gradientEnergy := by
  intro V _ _ H _ I M _ _ f speed g df D N γ c t
  refine hasDerivAt_iff_hasFDerivAt.mpr (((D _).comp t (c t)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext_ring ?_))
  change df (γ t) ((1:ℝ) • -g (γ t)) = (1:ℝ) • (-(speed (γ t))^2)
  rw [one_smul,one_smul,map_neg,N]

section
variable {X : Type*} [MetricSpace X] {f slope : X → ℝ} {flow : ℝ → X → X}

theorem decreases (D : Descent f slope flow) (x : X) : Antitone (fun t => f (flow t x)) :=
  antitone_of_hasDerivAt_nonpos (D.energy x) fun _ => neg_nonpos.mpr (sq_nonneg _)

theorem stays (D : Descent f slope flow) {p x : X} {r b : ℝ} (B : barrier f slope p r b)
    (hx : x ∈ seed f p r b) {t : ℝ} (ht : 0 ≤ t) : flow t x ∈ seed f p r b := by
  have en (s : ℝ) (hs : 0 ≤ s) : f (flow s x) < b :=
    (decreases D x hs).trans_lt (by simpa [D.atZero] using hx.2)
  refine ⟨mem_ball.mpr <| lt_of_not_ge fun h => ?_,en t ht⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc ht ((D.path x).dist continuous_const).continuousOn
    ⟨by simpa [D.atZero] using (mem_ball.mp hx.1).le,h⟩
  exact (B.2.2.1 _ e).not_gt (en s hs.1)

theorem attracted (D : Descent f slope flow) {p x : X} {r b s : ℝ} (B : barrier f slope p r b)
    (hx : flow s x ∈ seed f p r b) : x ∈ basin flow p := by
  obtain ⟨y,hc,hy⟩ := D.criticalLimit x
  refine B.2.2.2 y (le_of_tendsto (hy.dist tendsto_const_nhds) <| (eventually_ge_atTop s).mono fun t ht => ?_)
    ((le_of_tendsto ((D.potential.tendsto y).comp hy) <| (eventually_ge_atTop s).mono fun _ h =>
      decreases D x h).trans_lt hx.2) hc ▸ hy
  simpa only [← D.addTime,sub_add_cancel] using (mem_ball.mp (stays D B hx (sub_nonneg.mpr ht)).1).le

theorem membership (D : Descent f slope flow) {p : X} {r b : ℝ} (B : barrier f slope p r b) :
    Monotone (entry flow f p r b) ∧ (⋃ n,entry flow f p r b n) = basin flow p := by
  refine ⟨fun m n h x hx => ?_,Set.ext fun x => mem_iUnion.trans ⟨fun ⟨_,h⟩ => attracted D B h,fun h => ?_⟩⟩
  · have := stays D B hx (sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr h))
    rwa [← D.addTime,sub_add_cancel] at this
  · exact ((Tendsto.comp h tendsto_natCast_atTop_atTop).eventually
      ((isOpen_ball.inter (isOpen_Iio.preimage D.potential)).mem_nhds ⟨mem_ball_self B.1,B.2.1⟩)).exists
end

theorem measureBounds : volumeEstimate := by
  intro X _ _ _ _ μ _ f slope flow D
  refine ⟨fun p ⟨_,R,hR,h⟩ => ?_,fun p r b B => ?_,?_⟩
  · obtain ⟨b,hb,H⟩ := (isClosed_sphere (x := p) (ε := R)).isCompact.exists_forall_le'
      D.potential.continuousOn fun x (hx : dist x p = R) => (h x (hx ▸ hR) hx.le).1
    exact ⟨R,b,hR,hb,H,fun x hx _ hc => by_contra fun hn => (h x (dist_pos.mpr hn) hx).2 hc⟩
  · have ⟨m,e⟩ := membership D B
    rw [← e]
    exact ⟨m,rfl,fun n => measure_mono (subset_iUnion _ n),tendsto_measure_iUnion_atTop m⟩
  · intro k p r b inj B E U
    refine ⟨fun i n => (measure_mono fun x hx => ?_).trans (measure_union_le (E i n) (U n)),?_⟩
    · refine (em (x ∈ ⋃ j,E j n)).imp (fun h => ?_) id
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact inj (tendsto_nhds_unique hx ((membership D (B j)).2.subset (subset_iUnion _ n hj))) ▸ hj
    · have h : (⋃ i,basin flow (p i))ᶜ = ⋂ n,U n := by
        simp only [U,E,← compl_iUnion,← (membership D (B _)).2]
        rw [iUnion_comm]
      rw [h]
      exact tendsto_measure_iInter_atTop (s := U) (fun n => (isOpen_iUnion fun i =>
        (isOpen_ball.inter (isOpen_Iio.preimage D.potential)).preimage
          (D.slice n)).measurableSet.compl.nullMeasurableSet)
        (fun m n h => compl_subset_compl.mpr (iUnion_mono fun i => (membership D (B i)).1 h))
        ⟨0,measure_ne_top μ _⟩

theorem anti {g g' : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (g' t) t ∧ g' t ≤ 0) :
    AntitoneOn g (Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (HasDerivAt.continuousOn fun t ht => (h t ht).1)
    (fun t ht => (h t (interior_subset ht)).1.hasDerivWithinAt) fun t ht => (h t (interior_subset ht)).2

theorem localEstimate : localVolumeEstimate := by
  intro X _ _ μ f slope flow D p r b s L B hL hs gap control
  suffices h : ball p s ⊆ basin flow p from ⟨h,measure_mono h⟩
  intro x hx
  obtain ⟨γ,v,w,h0,h1,v0,H⟩ := control x hx
  have md : dist x p < s := mem_ball.mp hx
  have lin (t) (ht : t ∈ Icc (0:ℝ) 1) : v t ≤ L*s^2*t := by
    have := anti (fun t ht => ⟨(H t ht).2.1.sub ((hasDerivAt_id t).const_mul (L*s^2)),
      by simpa using (H t ht).2.2.trans (by gcongr)⟩) (left_mem_Icc.mpr zero_le_one) ht ht.1
    simpa [v0] using this
  have := anti (fun t ht => ⟨(H t ht).1.sub ((hasDerivAt_pow 2 t).const_mul (L*s^2/2)),
    by norm_num; linarith [lin t ht]⟩) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp [h0,h1] at this
  refine attracted D B (s := 0) ?_
  rw [D.atZero]
  exact ⟨mem_ball.mpr (md.trans_le hs),show f x < b by linarith⟩

theorem ddf (a x : ℝ) : HasDerivAt (slope1 a) (curve2 a x) x :=
  ((((hasDerivAt_cos x).sub_const a).mul (hasDerivAt_sin x)).div_const (1-a)).congr_deriv
    (by rw [curve2]; ring)

theorem bdd {g : ℝ → ℝ} (c : Continuous g) (p : Function.Periodic g (2*π)) : ∃ C, ∀ x, ‖g x‖₊ ≤ C :=
  have ⟨C,h⟩ := ((p.comp (‖·‖₊)).compact_of_continuous two_pi_pos.ne' c.nnnorm).bddAbove
  ⟨C,fun x => h ⟨x,rfl⟩⟩

theorem lipSlope (a : ℝ) : ∃ K, LipschitzWith K (slope1 a) :=
  have ⟨C,h⟩ := bdd (g := curve2 a) (by unfold curve2; fun_prop) fun x => by simp [curve2]
  ⟨C,lipschitzWith_of_nnnorm_deriv_le (fun x => (ddf a x).differentiableAt) fun x => (ddf a x).deriv ▸ h x⟩

theorem boundSide {a e : ℝ} {u : ℝ → ℝ} (du : ∀ t, HasDerivAt u (-slope1 a (u t)) t)
    (he : slope1 a e = 0) : (u 0 ≤ e → ∀ t, u t ≤ e) ∧ (e ≤ u 0 → ∀ t, e ≤ u t) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have avoid s (hs : u s = e) t : u t = e := by
    obtain ⟨K,hK⟩ := lipSlope a
    exact congrFun (ODE_solution_unique_univ (v := fun _ y => -slope1 a y) (s := fun _ => univ)
      (g := fun _ => e) (t₀ := s) (fun _ => hK.neg.lipschitzOnWith) (fun t => ⟨du t,trivial⟩)
      (fun t => ⟨by simpa [he] using hasDerivAt_const t e,trivial⟩) hs) t
  refine ⟨fun h t => le_of_not_gt fun h' => ?_,fun h t => le_of_not_gt fun h' => ?_⟩
  · obtain ⟨s,hs⟩ := intermediate_value_univ 0 t hc ⟨h,h'.le⟩
    exact h'.ne' (avoid s hs t)
  · obtain ⟨s,hs⟩ := intermediate_value_univ t 0 hc ⟨h'.le,h⟩
    exact h'.ne (avoid s hs t)

theorem globalPaths : circleExistence := fun a => by
  obtain ⟨K,hK⟩ := lipSlope a
  obtain ⟨L,bound⟩ := bdd (g := slope1 a) (by unfold slope1; fun_prop) fun x => by simp [slope1]
  have localPath (x : ℝ) : ∃ γ : ℝ → ℝ, γ 0 = x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ)) γ (fun x => -slope1 a x) (Ioo (-1) 1) := by
    have ode : IsPicardLindelof (fun _ x => -slope1 a x) (⟨0,by norm_num⟩ : Icc (-1:ℝ) 1) x L 0 L K :=
      ⟨fun _ _ => hK.neg.lipschitzOnWith,fun _ _ => continuousOn_const,
       fun _ _ z _ => (norm_neg _).trans_le (bound z),by simp⟩
    obtain ⟨γ,hx,hd⟩ := ode.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨γ,hx,fun t ht => hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr
      ((hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).hasFDerivWithinAt⟩
  choose γ hi hd using fun x => exists_isMIntegralCurve_of_isMIntegralCurveOn
    (contMDiff_vectorSpace_iff_contDiff.mpr (by unfold slope1; fun_prop)) one_pos localPath x
  exact ⟨fun t x => γ x t,hi,fun x t => hasDerivAt_iff_hasFDerivAt.mpr
    (hasMFDerivAt_iff_hasFDerivAt.mp (hd x t))⟩

theorem classify {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) π) {u : ℝ → ℝ}
    (du : ∀ t, HasDerivAt u (-slope1 (cos θ) (u t)) t) : Tendsto u atTop (𝓝 0) ↔ |u 0| < θ := by
  wlog h : 0 ≤ u 0 generalizing u
  · have := this (u := fun t => -u t) (fun t => (du t).neg.congr_deriv (by simp [slope1,neg_div]))
      (neg_nonneg.mpr (le_of_not_ge h))
    rw [abs_neg] at this
    exact ⟨fun l => this.mp (by simpa using l.neg),fun h => by simpa using (this.mpr h).neg⟩
  have e : slope1 (cos θ) θ = 0 := by simp [slope1]
  rw [abs_of_nonneg h]
  refine ⟨fun l => lt_of_not_ge fun h' => hθ.1.not_ge (ge_of_tendsto' l ((boundSide du e).2 h')),fun h' => ?_⟩
  have lo := (boundSide du (e := 0) (by simp [slope1])).2 h
  have hi := (boundSide du e).1 h'.le
  have one : cos θ < 1 := cos_zero ▸ cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  have ant : Antitone u := antitone_of_hasDerivAt_nonpos du fun t => neg_nonpos.mpr <|
    div_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (lo t) hθ.2.le (hi t)))
      (sin_nonneg_of_nonneg_of_le_pi (lo t) ((hi t).trans hθ.2.le))) (sub_pos.mpr one).le
  have lim := tendsto_atTop_ciInf ant ⟨0,forall_mem_range.mpr lo⟩
  generalize (⨅ t,u t) = L at lim
  obtain hL|hL := (ge_of_tendsto' lim lo).eq_or_lt
  · exact hL ▸ lim
  have Lθ := (ant.le_of_tendsto lim 0).trans_lt h'
  have sm : Continuous (slope1 (cos θ)) := by unfold slope1; fun_prop
  choose c hc he using fun t : ℝ => exists_hasDerivAt_eq_slope u _ (lt_add_one t)
    (HasDerivAt.continuousOn fun t _ => du t) fun t _ => du t
  have l := (sm.tendsto L).neg.comp (lim.comp (tendsto_atTop_mono (fun t => (hc t).1.le) tendsto_id))
  have l' := (lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub lim
  have zero := tendsto_nhds_unique l (l'.congr fun t => by simp [he])
  rw [sub_self,neg_eq_zero] at zero
  exact absurd zero (div_pos (mul_pos (sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hL.le hθ.2.le Lθ))
    (sin_pos_of_pos_of_lt_pi hL (Lθ.trans hθ.2))) (sub_pos.mpr one)).ne'

theorem circleResult : circleEstimate := by
  intro θ hθ
  have ha : cos θ^2 < 1 := by nlinarith [sin_sq_add_cos_sq θ, sin_pos_of_mem_Ioo hθ]
  have hn : 0 < 1-cos θ := by nlinarith
  refine ⟨fun x => by simp [potential],fun x => ⟨?_,ddf _ _,fun h e => ?_⟩,by simp [potential],
    by simp [slope1],by simp [curve2,hn.ne'],fun flow init law => ?_⟩
  · refine ((((hasDerivAt_cos x).sub_const _).pow 2).const_sub _ |>.div_const _).congr_deriv ?_
    rw [slope1]; field_simp; ring
  · simp [slope1,curve2,hn.ne',sub_eq_zero] at h e
    have t := sin_sq_add_cos_sq x
    rcases h with h|h <;> rw [h] at e t <;> nlinarith [sq_nonneg (cos x - cos θ)]
  · have A : basin flow 0 = Ioo (-θ) θ := Set.ext fun x =>
      (classify hθ (law x)).trans (by rw [init]; exact abs_lt)
    rw [A,inter_eq_right.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg hθ.2.le) hθ.2.le)),
      Real.volume_real_Ioo_of_le (by linarith [hθ.1])]
    exact ⟨rfl,by ring⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_262433.main :=
  ⟨dissipation,measureBounds,localEstimate,globalPaths,circleResult⟩
