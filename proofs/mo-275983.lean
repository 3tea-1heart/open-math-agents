import OMAStatements.S_mo_275983

open Filter Topology InnerProductSpace Laplacian
open scoped RealInnerProductSpace

namespace OMA.S_mo_275983

private lemma second_nonpos {g : ℝ → ℝ} (h : IsLocalMax g 0) (hc : ContinuousAt g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] (fun _ => g 0) := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, g t ≤ g 0 from h,
      show ∀ᶠ t in 𝓝 0, g 0 ≤ g t from hl] with t ht ht'
    exact le_antisymm ht ht'
  rw [he.deriv.deriv_eq] at hp
  simp at hp

private lemma lap_nonpos {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hm : IsLocalMax f z) : Δ f z ≤ 0 := by
  have dir (v : ℂ) : iteratedFDeriv ℝ 2 f z (fun _ => v) ≤ 0 := by
    let p : ℝ → ℂ := fun s => z + s • v
    have hp : ContinuousAt p 0 := by unfold p; fun_prop
    have h0 : p 0 = z := by simp [p]
    have hmax : IsLocalMax f (p 0) := h0.symm ▸ hm
    have hd : ContDiffAt ℝ 2 f (p 0) := h0.symm ▸ hf
    have h := second_nonpos (hmax.comp_continuous hp) (hd.continuousAt.comp hp)
    have he : deriv (f ∘ p) =ᶠ[𝓝 0]
        (fun t => iteratedFDeriv ℝ 1 f (p t) (fun _ => v)) := by
      filter_upwards [hp.eventually (hd.eventually (by simp))] with t ht
      rw [iteratedFDeriv_one_apply]
      exact DifferentiableAt.deriv_comp_add_smul (x := z) (y := v) (t := t)
        (ht.differentiableAt two_ne_zero)
    have he' := ContDiffAt.deriv_fderiv_add_smul (𝕜 := ℝ) (n := 1) (x := z) (y := v)
      (t := 0) (f := f) hd
    rw [he.deriv_eq] at h
    exact (by simpa [p] using (he' ▸ h : iteratedFDeriv ℝ 2 f (p 0) (fun _ => v) ≤ 0))
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at dir ⊢
  exact add_nonpos (dir 1) (dir Complex.I)

private lemma lap_log_harmonic {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z)
    (hne : f z ≠ 0) :
    Δ (Real.log ∘ f) z =
      -((fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) / (f z) ^ 2 := by
  have hd := hf.1.differentiableAt two_ne_zero
  have hd' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (Real.log ∘ f) =ᶠ[𝓝 z]
      fun x => (f x)⁻¹ • fderiv ℝ f x := by
    filter_upwards [hf.eventually, hd.continuousAt.eventually_ne hne] with x hx hnx
    exact fderiv.log (hx.1.differentiableAt two_ne_zero) hnx
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt z hd.hasFDerivAt
  change HasFDerivAt (fun y => (f y)⁻¹) _ z at hi
  have hzero : Δ f z = 0 := hf.2.eq_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hzero ⊢
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_fun_smul hi.differentiableAt hd', hi.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, div_eq_mul_inv]
  linear_combination (f z)⁻¹ * hzero

private lemma log_radius_grad (a z : ℂ) (hn : 0 < ‖z - a‖) :
    let t := fun w : ℂ => Real.log ‖w - a‖
    (fderiv ℝ t z 1) ^ 2 + (fderiv ℝ t z Complex.I) ^ 2 = 1 / ‖z - a‖ ^ 2 := by
  intro t
  have ht : HarmonicAt t z :=
    AnalyticAt.harmonicAt_log_norm (f := fun w => w - a) (by fun_prop) (norm_pos_iff.mp hn)
  have hsq := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq
  have he : (fun w : ℂ => Real.log (‖w - a‖ ^ 2)) = (fun w => 2 * t w) := by
    ext w
    simp [t, Real.log_pow]
  have he' := (hsq.log (by change ‖z - a‖ ^ 2 ≠ 0; positivity)).fderiv
  change fderiv ℝ (fun w : ℂ => Real.log (‖w - a‖ ^ 2)) z = _ at he'
  rw [he, fderiv_const_mul (ht.1.differentiableAt two_ne_zero)] at he'
  have hv (v : ℂ) : fderiv ℝ t z v = ⟪z - a, v⟫ / ‖z - a‖ ^ 2 := by
    have h := DFunLike.congr_fun he' v
    simp [two_smul, div_eq_mul_inv] at h ⊢
    linarith
  have hsum : ⟪z - a, (1 : ℂ)⟫ ^ 2 + ⟪z - a, Complex.I⟫ ^ 2 = ‖z - a‖ ^ 2 := by
    simpa using Complex.orthonormalBasisOneI.sum_sq_inner_left (z - a)
  rw [hv, hv, div_pow, div_pow, ← add_div, hsum]
  field_simp

private lemma product_bound {d r l u : ℝ} (hr : 0 < r) (hl : 0 < l) (hu : 0 < u)
    (hd : d ^ 2 ≤ (1 / r ^ 2) / l ^ 2 + (1 / r ^ 2) / u ^ 2) :
    d * r * l * u ≤ l + u := by
  field_simp at hd
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hd, mul_pos hl hu]

-- 在圆环的内部正极大点，对乘积取对数后用 Δ 的符号比较曲率。
private lemma at_peak {ρ : ℂ → ℝ} {a z : ℂ} {A B : ℝ}
    (hr : 0 < ‖z - a‖) (hl : A < Real.log ‖z - a‖) (hu : Real.log ‖z - a‖ < B)
    (hd : 0 < ρ z) (hc : ContinuousAt ρ z)
    (hs : ContDiffAt ℝ 2 (Real.log ∘ ρ) z) (hk : ρ z ^ 2 ≤ Δ (Real.log ∘ ρ) z)
    (hm : IsLocalMax (fun w => ρ w * ‖w - a‖ * (Real.log ‖w - a‖ - A) *
      (B - Real.log ‖w - a‖)) z) :
    ρ z * ‖z - a‖ * (Real.log ‖z - a‖ - A) * (B - Real.log ‖z - a‖) ≤ B - A := by
  let t := fun w : ℂ => Real.log ‖w - a‖
  let l := fun w => t w - A
  let u := fun w => B - t w
  have ht : HarmonicAt t z :=
    AnalyticAt.harmonicAt_log_norm (f := fun w => w - a) (by fun_prop) (norm_pos_iff.mp hr)
  have hL : HarmonicAt l z := ht.sub (harmonicAt_const A)
  have hU : HarmonicAt u z := (harmonicAt_const B).sub ht
  have pl : 0 < l z := sub_pos.mpr hl
  have pu : 0 < u z := sub_pos.mpr hu
  have cr : ContinuousAt (fun w : ℂ => ‖w - a‖) z := by fun_prop
  have hmax : IsLocalMax ((Real.log ∘ ρ) + t + (Real.log ∘ l) + (Real.log ∘ u)) z := by
    change ∀ᶠ w in 𝓝 z, ρ w * ‖w - a‖ * l w * u w ≤ ρ z * ‖z - a‖ * l z * u z at hm
    change ∀ᶠ w in 𝓝 z, Real.log (ρ w) + Real.log ‖w - a‖ + Real.log (l w) +
        Real.log (u w) ≤ Real.log (ρ z) + Real.log ‖z - a‖ + Real.log (l z) + Real.log (u z)
    filter_upwards [hm, hc.eventually (eventually_gt_nhds hd), cr.eventually (eventually_gt_nhds hr),
      hL.1.continuousAt.eventually (eventually_gt_nhds pl),
      hU.1.continuousAt.eventually (eventually_gt_nhds pu)] with w hw hwρ hwr hwl hwu
    rw [← Real.exp_le_exp]
    simp only [Real.exp_add, Real.exp_log hwρ, Real.exp_log hwr, Real.exp_log hwl,
      Real.exp_log hwu, Real.exp_log hd, Real.exp_log hr, Real.exp_log pl, Real.exp_log pu]
    exact hw
  have dl : ContDiffAt ℝ 2 (Real.log ∘ l) z := hL.1.log pl.ne'
  have du : ContDiffAt ℝ 2 (Real.log ∘ u) z := hU.1.log pu.ne'
  have d₁ : ContDiffAt ℝ 2 ((Real.log ∘ ρ) + t) z := hs.add ht.1
  have d₂ : ContDiffAt ℝ 2 ((Real.log ∘ ρ) + t + (Real.log ∘ l)) z := d₁.add dl
  have h := lap_nonpos (f := (Real.log ∘ ρ) + t + (Real.log ∘ l) + (Real.log ∘ u))
    (d₂.add du) hmax
  have ht0 : Δ t z = 0 := ht.2.eq_of_nhds
  have gl : fderiv ℝ l z = fderiv ℝ t z := fderiv_sub_const A
  have gu : fderiv ℝ u z = -fderiv ℝ t z := fderiv_const_sub B
  have hgrad : (fderiv ℝ t z 1) ^ 2 + (fderiv ℝ t z Complex.I) ^ 2 = 1 / ‖z - a‖ ^ 2 :=
    log_radius_grad a z hr
  rw [d₂.laplacian_add du, d₁.laplacian_add dl,
    hs.laplacian_add ht.1, ht0, lap_log_harmonic hL pl.ne', lap_log_harmonic hU pu.ne',
    gl, gu] at h
  simp only [neg_apply, neg_sq, hgrad, neg_div] at h
  have hbound : ρ z ^ 2 ≤ (1 / ‖z - a‖ ^ 2) / l z ^ 2 + (1 / ‖z - a‖ ^ 2) / u z ^ 2 :=
    by linarith only [h, hk]
  have he : l z + u z = B - A := by unfold l u; ring
  exact (product_bound hr pl pu hbound).trans_eq he

-- 两个对数因子使比较用的乘积在圆环的两条边界上都为零。
private lemma annulus_bound {ρ : ℂ → ℝ} {a z : ℂ} {A B : ℝ}
    (hr : 0 < ‖z - a‖) (hA : A < Real.log ‖z - a‖) (hB : Real.log ‖z - a‖ < B)
    (hc : ∀ w : ℂ, Real.exp A ≤ ‖w - a‖ → ‖w - a‖ ≤ Real.exp B → ContinuousAt ρ w)
    (hk : ∀ w : ℂ, Real.exp A ≤ ‖w - a‖ → ‖w - a‖ ≤ Real.exp B → 0 < ρ w →
      ContDiffAt ℝ 2 (Real.log ∘ ρ) w ∧ ρ w ^ 2 ≤ Δ (Real.log ∘ ρ) w) :
    ρ z * ‖z - a‖ * (Real.log ‖z - a‖ - A) * (B - Real.log ‖z - a‖) ≤ B - A := by
  let K := {w : ℂ | Real.exp A ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ Real.exp B}
  let F := fun w : ℂ => ρ w * ‖w - a‖ * (Real.log ‖w - a‖ - A) * (B - Real.log ‖w - a‖)
  have hz : z ∈ K := ⟨((Real.lt_log_iff_exp_lt hr).mp hA).le,
    ((Real.log_lt_iff_lt_exp hr).mp hB).le⟩
  have cr : Continuous (fun w : ℂ => ‖w - a‖) := by fun_prop
  have hK : IsCompact K := by
    refine (isCompact_closedBall a (Real.exp B)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const cr).inter (isClosed_le cr continuous_const)
    · intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hw.2
  have cf : ContinuousOn F K := by
    intro w hw
    have ct := cr.continuousAt.log ((Real.exp_pos A).trans_le hw.1).ne'
    exact ((((hc w hw.1 hw.2).mul cr.continuousAt).mul
      (ct.sub continuousAt_const)).mul (continuousAt_const.sub ct)).continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ cf
  have hzy : F z ≤ F y := isMaxOn_iff.mp hmax z hz
  change F z ≤ B - A
  by_contra! hbad
  have hp : 0 < F y := (sub_pos.mpr (hA.trans hB)).trans (hbad.trans_le hzy)
  have hyr := (Real.exp_pos A).trans_le hy.1
  have hyl : A < Real.log ‖y - a‖ := by
    refine lt_of_le_of_ne ((Real.le_log_iff_exp_le hyr).mpr hy.1) ?_
    intro he
    simp [F, ← he] at hp
  have hyu : Real.log ‖y - a‖ < B := by
    refine lt_of_le_of_ne ((Real.log_le_iff_le_exp hyr).mpr hy.2) ?_
    intro he
    simp [F, he] at hp
  have hyd : 0 < ρ y :=
    (mul_pos_iff_of_pos_right hyr).mp ((mul_pos_iff_of_pos_right (sub_pos.mpr hyl)).mp
      ((mul_pos_iff_of_pos_right (sub_pos.mpr hyu)).mp hp))
  have hn : K ∈ 𝓝 y := by
    have hl := (Real.lt_log_iff_exp_lt hyr).mp hyl
    have hu := (Real.log_lt_iff_lt_exp hyr).mp hyu
    exact inter_mem (cr.continuousAt.eventually (eventually_ge_nhds hl))
      (cr.continuousAt.eventually (eventually_le_nhds hu))
  obtain ⟨hs, hk'⟩ := hk y hy.1 hy.2 hyd
  exact (hbad.trans_le hzy).not_ge
    (at_peak hyr hyl hyu hyd (hc y hy.1 hy.2) hs hk' (hmax.isLocalMax hn))

-- 固定内点，对所有内外半径使用圆环估计。若尖点界不成立，
-- 可先把外圆取到足够靠近边界，再把内圆取得足够小，导出矛盾。
private lemma exhaust_annuli {d t T : ℝ} (hd : 0 ≤ d)
    (h : ∀ A B : ℝ, A < t → t < B → B < T → d * (t - A) * (B - t) ≤ B - A) :
    d * (T - t) ≤ 1 := by
  by_contra! hbad
  have hd' : 0 < d := lt_of_le_of_ne hd (by intro he; rw [← he] at hbad; norm_num at hbad)
  have hgap : 1 / d < T - t := (div_lt_iff₀ hd').mpr (by linarith)
  obtain ⟨B, hB, hBT⟩ := exists_between (show t + 1 / d < T by linarith)
  have htb : t < B := lt_trans (lt_add_of_pos_right _ (by positivity)) hB
  have hpos : 0 < d * (B - t) - 1 := by
    have ht := (div_lt_iff₀ hd').mp (show 1 / d < B - t by linarith)
    linarith
  obtain ⟨L, hL⟩ := exists_gt ((B - t) / (d * (B - t) - 1))
  have hL' := (div_lt_iff₀ hpos).mp hL
  have hLp := (div_pos (sub_pos.mpr htb) hpos).trans hL
  have hb := h (t - L) B (by linarith) htb hBT
  linarith only [hb, hL']

end OMA.S_mo_275983

open OMA.S_mo_275983

theorem OMA.solution : type_of% @OMA.S_mo_275983.main := by
  intro S ρ hpos hc hk
  have cusp (a z : ℂ) (R : ℝ) (hne : z ≠ a) (hz : ‖z - a‖ < R)
      (hfree : ∀ w : ℂ, w ≠ a → ‖w - a‖ < R → w ∉ S) :
      ρ z * ‖z - a‖ * Real.log (R / ‖z - a‖) ≤ 1 := by
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hR := hr.trans hz
    rw [Real.log_div hR.ne' hr.ne']
    apply exhaust_annuli (mul_nonneg (hc z (hfree z hne hz)).1 hr.le)
    intro A B hA hB hBR
    have hout := (Real.lt_log_iff_exp_lt hR).mp hBR
    have hK (w : ℂ) (hl : Real.exp A ≤ ‖w - a‖) (hu : ‖w - a‖ ≤ Real.exp B) : w ∉ S :=
      hfree w (sub_ne_zero.mp (norm_pos_iff.mp ((Real.exp_pos A).trans_le hl))) (hu.trans_lt hout)
    exact annulus_bound hr hA hB (fun w hl hu => (hc w (hK w hl hu)).2)
      (fun w hl hu => hk w (hK w hl hu))
  refine ⟨?_, cusp⟩
  obtain ⟨z, hz, hp⟩ := hpos
  -- 如果 S 只可能含 a，就能把以 a 为中心的穿孔圆盘取得任意大。
  have other (a : ℂ) (hne : z ≠ a) : ∃ b ∈ S, b ≠ a := by
    by_contra! honly
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd := mul_pos hp hr
    let R := Real.exp (Real.log ‖z - a‖ + 2 / (ρ z * ‖z - a‖))
    have hR : ‖z - a‖ < R :=
      (Real.log_lt_iff_lt_exp hr).mp (lt_add_of_pos_right _ (by positivity))
    have h := cusp a z R hne hR (fun w hw _ hwS => hw (honly w hwS))
    unfold R at h
    rw [Real.log_div (Real.exp_pos _).ne' hr.ne', Real.log_exp,
      add_sub_cancel_left, mul_div_cancel₀ _ hd.ne'] at h
    norm_num at h
  obtain ⟨c, hc'⟩ := exists_ne z
  obtain ⟨a, ha, _⟩ := other c hc'.symm
  obtain ⟨b, hb, hba⟩ := other a (fun e => hz (e.symm ▸ ha))
  exact ⟨a, ha, b, hb, hba.symm⟩
