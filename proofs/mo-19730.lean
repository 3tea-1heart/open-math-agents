import OMAStatements.S_mo_19730

namespace OMA_mo_19730_proof

open scoped Topology Matrix BigOperators
open Filter MeasureTheory Set OMA.S_mo_19730

/-! ### Section 1: Squared norm, Gaussian integral, and Mathai-Quillen Thom form (Q1) -/

private lemma sqNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqNorm_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < sqNorm x := by
  have hex : ∃ i : Fin m, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  rcases hex with ⟨i, hi⟩
  have hle : (x i) ^ 2 ≤ sqNorm x :=
    Finset.single_le_sum (f := fun j : Fin m => (x j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hle

private lemma sqNorm_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma sqNorm_update {m : ℕ} (x : Fin m → ℝ) (j : Fin m) (u : ℝ) :
    sqNorm (Function.update x j u) = sqNorm x - (x j) ^ 2 + u ^ 2 := by
  dsimp [sqNorm]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun i => (Function.update x j u i) ^ 2) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun i => (x i) ^ 2) (Finset.mem_univ j)
  have hsum : ∑ i ∈ Finset.univ.erase j, (Function.update x j u i) ^ 2 =
      ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← h1, ← h2, Function.update_self, hsum]
  ring

private lemma hasDerivAt_sqNorm_update {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun u : ℝ => sqNorm (Function.update x j u)) (2 * x j) (x j) := by
  have hfun : (fun u : ℝ => sqNorm (Function.update x j u)) =
      fun u : ℝ => (sqNorm x - (x j) ^ 2) + u ^ 2 := funext (sqNorm_update x j)
  rw [hfun]
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * (x j) ^ (2 - 1)) (x j) := hasDerivAt_pow 2 (x j)
  simpa using hsq.const_add (sqNorm x - (x j) ^ 2)

private lemma integral_exp_neg_sqNorm (m : ℕ) {a : ℝ} (_ha : 0 < a) :
    ∫ x : Fin m → ℝ, Real.exp (-a * sqNorm x) = (Real.sqrt (Real.pi / a)) ^ m := by
  have hprod : (fun x : Fin m → ℝ => Real.exp (-a * sqNorm x)) =
      fun x => ∏ i : Fin m, Real.exp (-a * (x i) ^ 2) := by
    ext x
    simp only [sqNorm, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  change ∫ x : Fin m → ℝ, ∏ i : Fin m, Real.exp (-a * (x i) ^ 2) ∂(Measure.pi fun _ => volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (u : ℝ) => Real.exp (-a * u ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_exp_neg_sqNorm (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Fin m → ℝ => Real.exp (-a * sqNorm x)) := by
  have hprod : (fun x : Fin m → ℝ => Real.exp (-a * sqNorm x)) =
      fun x => ∏ i : Fin m, Real.exp (-a * (x i) ^ 2) := by
    ext x
    simp only [sqNorm, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod (f := fun (_ : Fin m) (u : ℝ) => Real.exp (-a * u ^ 2))
    (fun _ => integrable_exp_neg_mul_sq ha)

private lemma integral_mqDensity (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin m → ℝ, mqDensity m t x = 1 := by
  unfold mqDensity
  rw [integral_const_mul, integral_exp_neg_sqNorm m (sq_pos_of_pos ht)]
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq ht.le, ← mul_pow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [ht.ne', hpi]
  simp

private lemma integrable_mqDensity (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (mqDensity m t) :=
  (integrable_exp_neg_sqNorm m (sq_pos_of_pos ht)).const_mul _

private lemma mqDensity_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Fin m → ℝ) :
    0 ≤ mqDensity m t x := by
  unfold mqDensity
  have h1 : 0 ≤ t / Real.sqrt Real.pi := div_nonneg ht (Real.sqrt_nonneg _)
  exact mul_nonneg (pow_nonneg h1 m) (Real.exp_pos _).le

private lemma mqDensity_transgression {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Fin m → ℝ) :
    deriv (fun s => mqDensity m s x) t =
      ∑ j : Fin m, deriv (fun u => mqTransgression m t (Function.update x j u) j) (x j) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : HasDerivAt (fun s : ℝ => s / Real.sqrt Real.pi) (1 / Real.sqrt Real.pi) t :=
    (hasDerivAt_id t).div_const (Real.sqrt Real.pi)
  have hpow_d := h1.pow m
  have hexp_d := (((hasDerivAt_pow 2 t).neg).mul_const (sqNorm x)).exp
  have hlhs_d := hpow_d.mul hexp_d
  have hfun_mq : (fun s => mqDensity m s x) =
      (fun s => s / Real.sqrt Real.pi) ^ m *
        (fun s => Real.exp ((-fun u : ℝ => u ^ 2) s * sqNorm x)) := by
    ext s; simp [mqDensity]
  rw [hfun_mq, hlhs_d.deriv]
  have hrhs_term : ∀ j : Fin m,
      deriv (fun u => mqTransgression m t (Function.update x j u) j) (x j) =
        t ^ (m - 1) / (Real.sqrt Real.pi) ^ m * Real.exp (-t ^ 2 * sqNorm x) *
          (1 - 2 * t ^ 2 * (x j) ^ 2) := by
    intro j
    have hfun : (fun u => mqTransgression m t (Function.update x j u) j) =
        fun u => (t ^ (m - 1) / (Real.sqrt Real.pi) ^ m) *
          (((fun u : ℝ => Real.exp (-t ^ 2 * sqNorm (Function.update x j u))) * (id : ℝ → ℝ)) u) := by
      ext u
      simp only [mqTransgression, Function.update_self, Pi.mul_apply, id_eq]
      ring
    rw [hfun]
    have hexp_u := ((hasDerivAt_sqNorm_update x j).const_mul (-t ^ 2)).exp
    have hprod_u := hexp_u.mul (hasDerivAt_id (x j))
    rw [(hprod_u.const_mul (t ^ (m - 1) / (Real.sqrt Real.pi) ^ m)).deriv]
    simp only [Function.update_eq_self, id_eq]
    ring
  simp_rw [hrhs_term, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  change _ = t ^ (m - 1) / (Real.sqrt Real.pi) ^ m * Real.exp (-t ^ 2 * sqNorm x) *
    ((m : ℝ) - 2 * t ^ 2 * sqNorm x)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [div_pow, div_pow]
  have hpow_t : t ^ m = t ^ (m - 1) * t := by conv_lhs => rw [hm_eq, pow_succ]
  have hpow_pi : (Real.sqrt Real.pi) ^ m = (Real.sqrt Real.pi) ^ (m - 1) * Real.sqrt Real.pi := by
    conv_lhs => rw [hm_eq, pow_succ]
  rw [hpow_t, hpow_pi]
  field_simp [hpi]
  ring

private lemma mqDensity_tendsto_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    Tendsto (fun t => mqDensity m t x) atTop (nhds 0) := by
  have hsq : 0 < sqNorm x := sqNorm_pos_of_ne_zero hx
  have h1 : Tendsto (fun t : ℝ => t ^ m * Real.exp (-(sqNorm x * t ^ 2))) atTop (nhds 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have hcomp : Tendsto (fun t : ℝ => (sqNorm x * t ^ 2) ^ m * Real.exp (-(sqNorm x * t ^ 2)))
        atTop (nhds 0) := by
      refine hpow.comp ?_
      have hsqt : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact hsqt.const_mul_atTop hsq
    have hle : ∀ᶠ t : ℝ in atTop,
        0 ≤ t ^ m * Real.exp (-(sqNorm x * t ^ 2)) ∧
        t ^ m * Real.exp (-(sqNorm x * t ^ 2)) ≤
          (sqNorm x)⁻¹ ^ m * ((sqNorm x * t ^ 2) ^ m * Real.exp (-(sqNorm x * t ^ 2))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := by linarith
      refine ⟨mul_nonneg (pow_nonneg ht0 m) (Real.exp_pos _).le, ?_⟩
      have ht_le : t ^ m ≤ (t ^ 2) ^ m := by
        gcongr
        nlinarith
      have heq : (sqNorm x)⁻¹ ^ m * ((sqNorm x * t ^ 2) ^ m * Real.exp (-(sqNorm x * t ^ 2))) =
          (t ^ 2) ^ m * Real.exp (-(sqNorm x * t ^ 2)) := by
        rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
    have h0 : Tendsto (fun t : ℝ => (sqNorm x)⁻¹ ^ m *
        ((sqNorm x * t ^ 2) ^ m * Real.exp (-(sqNorm x * t ^ 2)))) atTop (nhds 0) := by
      simpa using hcomp.const_mul ((sqNorm x)⁻¹ ^ m)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)
  have h2 : (fun t : ℝ => mqDensity m t x) =
      fun t => (1 / (Real.sqrt Real.pi) ^ m) * (t ^ m * Real.exp (-(sqNorm x * t ^ 2))) := by
    ext t
    unfold mqDensity
    rw [div_pow]
    ring_nf
  rw [h2]
  simpa using h1.const_mul (1 / (Real.sqrt Real.pi) ^ m)

/-! ### Section 2: Local Poincaré-Hopf index theorem via Mathai-Quillen scaling (Q1) -/

private lemma local_poincare_hopf {m : ℕ} (_hm : 1 ≤ m)
    (U : Set (Fin m → ℝ)) (s : (Fin m → ℝ) → (Fin m → ℝ)) (x₀ : Fin m → ℝ)
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hs_cd : ContDiffOn ℝ 1 s U)
    (hs_inj : Set.InjOn s U) (hx₀ : x₀ ∈ U) (hs₀ : s x₀ = 0)
    (hdet_ne : ∀ x ∈ U, (fderiv ℝ s x).det ≠ 0)
    (φ : (Fin m → ℝ) → ℝ) (C : ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∀ x, |φ x| ≤ C) :
    Tendsto (fun t => ∫ x in U, φ x * mqDensity m t (s x) * (fderiv ℝ s x).det)
      atTop (nhds (realSign (fderiv ℝ s x₀).det * φ x₀)) := by
  -- Step 1: Constant sign of det(Ds) on preconnected open U
  have hdet_cont : ContinuousOn (fun x => (fderiv ℝ s x).det) U := by
    have hfd_cont : ContinuousOn (fderiv ℝ s) U :=
      (hs_cd.fderiv_of_isOpen hU_open (m := 0) (by norm_num)).continuousOn
    exact ContinuousLinearMap.continuous_det.comp_continuousOn hfd_cont
  let σ : ℝ := realSign (fderiv ℝ s x₀).det
  have hdet_sign : ∀ x ∈ U, (fderiv ℝ s x).det = σ * |(fderiv ℝ s x).det| := by
    have hconn_img : IsPreconnected ((fun x => (fderiv ℝ s x).det) '' U) :=
      hU_conn.image _ hdet_cont
    have h0_not : (0 : ℝ) ∉ (fun x => (fderiv ℝ s x).det) '' U := by
      rintro ⟨x, hx, h0⟩; exact hdet_ne x hx h0
    rcases lt_or_gt_of_ne (hdet_ne x₀ hx₀) with hneg | hpos
    · have hσ : σ = -1 := by
        dsimp [σ, realSign]; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
      intro x hx
      have hx_neg : (fderiv ℝ s x).det < 0 := by
        by_contra hge
        push Not at hge
        have hpos_x : 0 < (fderiv ℝ s x).det := lt_of_le_of_ne hge (hdet_ne x hx).symm
        have h0_mem : (0 : ℝ) ∈ (fun y => (fderiv ℝ s y).det) '' U :=
          hconn_img.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hpos_x.le⟩
        exact h0_not h0_mem
      rw [hσ, abs_of_neg hx_neg]; ring
    · have hσ : σ = 1 := by dsimp [σ, realSign]; rw [if_pos hpos]
      intro x hx
      have hx_pos : 0 < (fderiv ℝ s x).det := by
        by_contra hle
        push Not at hle
        have hneg_x : (fderiv ℝ s x).det < 0 := lt_of_le_of_ne hle (hdet_ne x hx)
        have h0_mem : (0 : ℝ) ∈ (fun y => (fderiv ℝ s y).det) '' U :=
          hconn_img.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hneg_x.le, hpos.le⟩
        exact h0_not h0_mem
      rw [hσ, abs_of_pos hx_pos, one_mul]
  -- Step 2: Inverse function theorem at x₀ and openness of s '' U
  have hlocal_equiv : ∀ x ∈ U, ∃ L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ),
      (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = fderiv ℝ s x := by
    intro x hx
    let A : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' (fderiv ℝ s x).toLinearMap
    have hAdet : IsUnit A.det := by
      rw [isUnit_iff_ne_zero]
      simpa [A, LinearMap.det_toMatrix'] using hdet_ne x hx
    have hinj : Function.Injective (fderiv ℝ s x).toLinearMap := by
      intro v₁ v₂ hv
      have h1 : A.mulVec v₁ = A.mulVec v₂ := by
        simpa [A, Matrix.toLin'_apply] using hv
      have h2 := congrArg A⁻¹.mulVec h1
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet] using h2
    have hbij : Function.Bijective (fderiv ℝ s x).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (fderiv ℝ s x).toLinearMap hbij
    refine ⟨e.toContinuousLinearEquiv, ?_⟩
    ext v; rfl
  have hopen_img : IsOpen (s '' U) := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨L, hL⟩ := hlocal_equiv x hx
    have hstrict : HasStrictFDerivAt s (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x := by
      rw [hL]
      exact (hs_cd.contDiffAt (hU_open.mem_nhds hx)).hasStrictFDerivAt (by norm_num)
    let e := hstrict.toOpenPartialHomeomorph s
    have hW_open : IsOpen (e.source ∩ U) := e.open_source.inter hU_open
    have hxW : x ∈ e.source ∩ U := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx⟩
    have hImg_open : IsOpen (e '' (e.source ∩ U)) :=
      e.isOpen_image_of_subset_source hW_open Set.inter_subset_left
    refine ⟨e '' (e.source ∩ U), ?_, hImg_open, ?_⟩
    · rintro _ ⟨z, ⟨hzs, hzU⟩, rfl⟩
      exact ⟨z, hzU, rfl⟩
    · exact ⟨x, hxW, rfl⟩
  let sInv : (Fin m → ℝ) → (Fin m → ℝ) := Function.invFunOn s U
  have hsInv_left : ∀ x ∈ U, sInv (s x) = x := fun x hx =>
    hs_inj (Function.invFunOn_mem (⟨x, hx, rfl⟩ : s x ∈ s '' U)) hx
      (Function.invFunOn_eq (⟨x, hx, rfl⟩ : s x ∈ s '' U))
  have hsInv_contOn : ContinuousOn sInv (s '' U) := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨L, hL⟩ := hlocal_equiv x hx
    have hstrict : HasStrictFDerivAt s (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) x := by
      rw [hL]
      exact (hs_cd.contDiffAt (hU_open.mem_nhds hx)).hasStrictFDerivAt (by norm_num)
    let e := hstrict.toOpenPartialHomeomorph s
    have hW_open : IsOpen (e.source ∩ U) := e.open_source.inter hU_open
    have hImg_open : IsOpen (e '' (e.source ∩ U)) :=
      e.isOpen_image_of_subset_source hW_open Set.inter_subset_left
    have hmem : s x ∈ e '' (e.source ∩ U) :=
      ⟨x, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx⟩, rfl⟩
    have hev : sInv =ᶠ[nhds (s x)] e.symm := by
      filter_upwards [hImg_open.mem_nhds hmem] with z hz
      rcases hz with ⟨w, ⟨hws, hwU⟩, rfl⟩
      change sInv (s w) = e.symm (e w)
      rw [hsInv_left w hwU, e.left_inv hws]
    have hc : ContinuousAt e.symm (s x) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds
        (e.map_source hstrict.mem_toOpenPartialHomeomorph_source))
    exact (hc.congr hev.symm).continuousWithinAt
  have hsInv_zero : sInv 0 = x₀ := by
    rw [← hs₀]; exact hsInv_left x₀ hx₀
  -- Step 3: Change of variables and rescaling y = t⁻¹ • w
  have hint_eq : ∀ t : ℝ, 0 < t →
      ∫ x in U, φ x * mqDensity m t (s x) * (fderiv ℝ s x).det =
        σ * ∫ w : Fin m → ℝ,
          (s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w) * mqDensity m 1 w := by
    intro t ht
    have hrew1 : ∫ x in U, φ x * mqDensity m t (s x) * (fderiv ℝ s x).det =
        σ * ∫ x in U, |(fderiv ℝ s x).det| • (φ (sInv (s x)) * mqDensity m t (s x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hU_open.measurableSet fun x hx => ?_
      conv_lhs => rw [hdet_sign x hx]
      rw [hsInv_left x hx, smul_eq_mul]
      ring
    rw [hrew1]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hU_open.measurableSet
      (fun x hx => ((hs_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      hs_inj (fun y => φ (sInv y) * mqDensity m t y)
    rw [← hcov]
    congr 1
    rw [← integral_indicator hopen_img.measurableSet]
    have hscale : ∫ y : Fin m → ℝ,
        (s '' U).indicator (fun z => φ (sInv z) * mqDensity m t z) y =
        ∫ w : Fin m → ℝ,
          (s '' U).indicator (fun z => φ (sInv z)) (t⁻¹ • w) * mqDensity m 1 w := by
      have hsub := Measure.integral_comp_smul (μ := (volume : Measure (Fin m → ℝ)))
        (f := fun y : Fin m → ℝ =>
          (s '' U).indicator (fun z => φ (sInv z) * mqDensity m t z) y) t⁻¹
      rw [show Module.finrank ℝ (Fin m → ℝ) = m by simp, inv_pow, inv_inv, abs_pow,
        abs_of_pos ht] at hsub
      have hmul : ∫ y : Fin m → ℝ,
          (s '' U).indicator (fun z => φ (sInv z) * mqDensity m t z) y =
          (t ^ m)⁻¹ * ∫ w : Fin m → ℝ,
            (s '' U).indicator (fun z => φ (sInv z) * mqDensity m t z) (t⁻¹ • w) := by
        have ht_ne : (t ^ m) ≠ 0 := (pow_pos ht m).ne'
        rw [hsub, smul_eq_mul, inv_mul_cancel_left₀ ht_ne]
      rw [hmul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : t⁻¹ • w ∈ s '' U
      · simp only [Set.indicator_of_mem hw]
        unfold mqDensity
        rw [sqNorm_smul]
        have ht_ne : t ≠ 0 := ht.ne'
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hsq : -t ^ 2 * ((t⁻¹) ^ 2 * sqNorm w) = -(1 : ℝ) ^ 2 * sqNorm w := by
          field_simp [ht_ne]
        rw [hsq, div_pow, div_pow, one_pow]
        field_simp [ht_ne, hpi]
        ring
      · simp only [Set.indicator_of_notMem hw, mul_zero, zero_mul]
    exact hscale
  -- Step 4: Dominated convergence as t → ∞
  have hdom : Tendsto (fun t : ℝ => ∫ w : Fin m → ℝ,
      (s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w) * mqDensity m 1 w)
      atTop (nhds (φ x₀)) := by
    have hlim_eq : φ x₀ = ∫ w : Fin m → ℝ, φ x₀ * mqDensity m 1 w := by
      rw [integral_const_mul, integral_mqDensity m zero_lt_one, mul_one]
    rw [hlim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w => max C 0 * mqDensity m 1 w) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsm_cont : Continuous (fun w : Fin m → ℝ => t⁻¹ • w) :=
        continuous_const_smul t⁻¹
      have hV_open : IsOpen ((fun w : Fin m → ℝ => t⁻¹ • w) ⁻¹' (s '' U)) :=
        hopen_img.preimage hsm_cont
      have hmeas1 : ContinuousOn (fun w : Fin m → ℝ => φ (sInv (t⁻¹ • w)))
          ((fun w : Fin m → ℝ => t⁻¹ • w) ⁻¹' (s '' U)) :=
        (hφ_cont.comp_continuousOn hsInv_contOn).comp hsm_cont.continuousOn (fun _ hx => hx)
      have hmeas3 : AEStronglyMeasurable
          (fun w : Fin m → ℝ => (s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w)) volume := by
        have hind_eq : (fun w : Fin m → ℝ => (s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w)) =
            ((fun w : Fin m → ℝ => t⁻¹ • w) ⁻¹' (s '' U)).indicator
              (fun w => φ (sInv (t⁻¹ • w))) := by
          ext w
          by_cases hw : t⁻¹ • w ∈ s '' U
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ _ from hw)]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ _ from hw)]
        rw [hind_eq]
        exact (aestronglyMeasurable_indicator_iff hV_open.measurableSet).mpr
          (hmeas1.aestronglyMeasurable hV_open.measurableSet)
      have hmq_cont : Continuous (mqDensity m 1) := by
        unfold mqDensity sqNorm
        exact continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)))
      exact hmeas3.mul hmq_cont.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mqDensity_nonneg m zero_le_one w)]
      have h1 : |(s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w)| ≤ max C 0 := by
        by_cases hw : t⁻¹ • w ∈ s '' U
        · rw [Set.indicator_of_mem hw]; exact (hφ_bd _).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hw, abs_zero]; exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right h1 (mqDensity_nonneg m zero_le_one w)
    · exact (integrable_mqDensity m zero_lt_one).const_mul _
    · refine Eventually.of_forall fun w => ?_
      have h0mem : (0 : Fin m → ℝ) ∈ s '' U := ⟨x₀, hx₀, hs₀⟩
      have htw : Tendsto (fun t : ℝ => t⁻¹ • w) atTop (nhds (0 : Fin m → ℝ)) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
        rwa [zero_smul] at h
      have hmem_ev : ∀ᶠ t : ℝ in atTop, t⁻¹ • w ∈ s '' U :=
        htw.eventually (hopen_img.mem_nhds h0mem)
      have hcont_at : ContinuousAt (fun y => φ (sInv y)) 0 :=
        (hφ_cont.comp_continuousOn hsInv_contOn).continuousAt (hopen_img.mem_nhds h0mem)
      have hφ_lim : Tendsto (fun t : ℝ => φ (sInv (t⁻¹ • w))) atTop (nhds (φ x₀)) := by
        have hcomp := hcont_at.tendsto.comp htw
        rw [hsInv_zero] at hcomp
        exact hcomp
      have hind_lim : Tendsto (fun t : ℝ =>
          (s '' U).indicator (fun y => φ (sInv y)) (t⁻¹ • w)) atTop (nhds (φ x₀)) := by
        refine hφ_lim.congr' ?_
        filter_upwards [hmem_ev] with t ht
        exact (Set.indicator_of_mem ht (fun y => φ (sInv y))).symm
      exact hind_lim.mul_const (mqDensity m 1 w)
  have hfinal := hdom.const_mul σ
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hint_eq t ht).symm

/-! ### Section 3: Chern-Weil polynomials, rank vanishing, and Harvey-Lawson matrices (Q2) -/

private lemma isUnit_det_of_injective {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hinj : Function.Injective A.mulVecLin) : IsUnit A.det := by
  have hbij : Function.Bijective A.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective A.mulVecLin hbij
  let B : Matrix (Fin r) (Fin r) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    ext i j
    have hBv : B.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
      change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) (Pi.single j 1) =
        e.symm (Pi.single j 1)
      rw [Matrix.toLin'_toMatrix']
      rfl
    have h1 : (A * B).mulVec (Pi.single j 1) = (1 : Matrix (Fin r) (Fin r) ℂ).mulVec (Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, hBv, Matrix.one_mulVec]
      exact e.apply_symm_apply (Pi.single j 1)
    have h2 := congrFun h1 i
    simpa [Matrix.mulVec_single] using h2
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

private lemma chernClass_conj {r k : ℕ} (Ω P : Matrix (Fin r) (Fin r) ℂ)
    (hP : IsUnit P.det) :
    chernClass k (P * Ω * P⁻¹) = chernClass k Ω := by
  unfold chernClass chernPoly
  congr 1
  have hPmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hmap_mul : ∀ A B : Matrix (Fin r) (Fin r) ℂ,
      (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := fun A B => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin r) (Fin r) ℂ).map Polynomial.C = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite]
  have hconj : 1 + (Polynomial.X : Polynomial ℂ) • (P * Ω * P⁻¹).map Polynomial.C =
      P.map Polynomial.C * (1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) * P⁻¹.map Polynomial.C := by
    rw [hmap_mul, hmap_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul]
    have h1 : P.map Polynomial.C * P⁻¹.map Polynomial.C = 1 := by
      rw [← hmap_mul, hPmul, hmap_one]
    rw [h1]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← hmap_mul,
    hPmul, hmap_one, Matrix.det_one, one_mul]

private lemma chernClass_eq_zero_of_finrank_lt {r k : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ)
    (hrank : Module.finrank ℂ (LinearMap.range Ω.mulVecLin) < k) :
    ∀ j : ℕ, k ≤ j → chernClass j Ω = 0 := by
  let K : Submodule ℂ (Fin r → ℂ) := LinearMap.ker Ω.mulVecLin
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl K
  let bK := Module.finBasis ℂ K
  let bK' := Module.finBasis ℂ K'
  let bSum : Module.Basis (Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ K')) ℂ (Fin r → ℂ) :=
    (bK.prod bK').map (Submodule.prodEquivOfIsCompl K K' hK')
  have hcard : Fintype.card (Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ K')) = r := by
    have := Module.finrank_eq_card_basis bSum
    simpa [Module.finrank_fin_fun] using this.symm
  let e : Fin (Module.finrank ℂ K) ⊕ Fin (Module.finrank ℂ K') ≃ Fin r :=
    Fintype.equivOfCardEq (by simpa using hcard)
  let b : Module.Basis (Fin r) ℂ (Fin r → ℂ) := bSum.reindex e
  let P : Matrix (Fin r) (Fin r) ℂ := Matrix.of (fun i j => b j i)
  have hP_mulVec : ∀ j : Fin r, P.mulVec (Pi.single j 1) = b j := by
    intro j; ext i; simp [P, Matrix.mulVec_single]
  have hP_inj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_sum : P.mulVec v = ∑ j : Fin r, v j • b j := by
      have : v = ∑ j : Fin r, v j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hP_mulVec]
    have h0 : ∑ j : Fin r, v j • b j = 0 := by rw [← hv_sum]; exact hv
    have h0' : Finsupp.linearCombination ℂ b (Finsupp.equivFunOnFinite.symm v) =
        Finsupp.linearCombination ℂ b 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using h0
    have hrepr := b.linearIndependent h0'
    ext j
    have := Finsupp.ext_iff.mp hrepr j
    simpa using this
  have hP_det : IsUnit P.det := isUnit_det_of_injective hP_inj
  let M : Matrix (Fin r) (Fin r) ℂ := P⁻¹ * Ω * P
  have hM_col_zero : ∀ i : Fin (Module.finrank ℂ K), ∀ row : Fin r, M row (e (Sum.inl i)) = 0 := by
    intro i row
    have hbi : b (e (Sum.inl i)) ∈ K := by
      have h1 : b (e (Sum.inl i)) = (bK i : Fin r → ℂ) := by
        simp [b, bSum]
      rw [h1]
      exact (bK i).2
    have hΩ0 : Ω.mulVec (b (e (Sum.inl i))) = 0 := hbi
    have hM0 : M.mulVec (Pi.single (e (Sum.inl i)) 1) = 0 := by
      dsimp [M]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_mulVec, hΩ0, Matrix.mulVec_zero]
    have := congrFun hM0 row
    simpa [Matrix.mulVec_single] using this
  let S_nz : Finset (Fin r) := Finset.univ.image (fun j : Fin (Module.finrank ℂ K') => e (Sum.inr j))
  have hS_nz_card : S_nz.card ≤ Module.finrank ℂ K' :=
    (Finset.card_image_le).trans (by simp)
  have hK'_dim : Module.finrank ℂ K' = Module.finrank ℂ (LinearMap.range Ω.mulVecLin) := by
    have hsum1 : Module.finrank ℂ K + Module.finrank ℂ K' = Module.finrank ℂ (Fin r → ℂ) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K K'
      rw [hK'.sup_eq_top, hK'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    have hsum2 := LinearMap.finrank_range_add_finrank_ker Ω.mulVecLin
    dsimp only [K] at hsum1
    omega
  have hdeg : (chernPoly M).natDegree ≤ S_nz.card := by
    unfold chernPoly
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ i : Fin r,
        ((1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C) (σ i) i).natDegree ≤
          if i ∈ S_nz then 1 else 0 := by
      intro i
      by_cases hi : i ∈ S_nz
      · rw [if_pos hi]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul]
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        have h1 : (if σ i = i then (1 : Polynomial ℂ) else 0).natDegree ≤ 1 := by
          split_ifs <;> simp
        have h2 : (Polynomial.X * Polynomial.C (M (σ i) i)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          simp
        exact max_le h1 h2
      · rw [if_neg hi]
        have hzero : M (σ i) i = 0 := by
          rcases hsum : e.symm i with a | a
          · have hi_eq : i = e (Sum.inl a) := by rw [← hsum, Equiv.apply_symm_apply]
            rw [hi_eq]; exact hM_col_zero a (σ (e (Sum.inl a)))
          · exfalso
            apply hi
            refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
            rw [← hsum, Equiv.apply_symm_apply]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          hzero, map_zero, smul_zero, add_zero]
        split_ifs <;> simp
    calc
      ∑ i : Fin r, ((1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C) (σ i) i).natDegree
          ≤ ∑ i : Fin r, (if i ∈ S_nz then 1 else 0) := Finset.sum_le_sum fun i _ => hterm i
      _ = S_nz.card := by simp
  intro j hj
  have hPinv_det : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hP_det.ringInverse
  have hEq : chernClass j Ω = chernClass j M := by
    have := chernClass_conj (k := j) Ω P⁻¹ hPinv_det
    have hinv : P⁻¹⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P hP_det
    rw [hinv] at this
    exact this.symm
  rw [hEq]
  unfold chernClass
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma isUnit_det_one_add_gram {r p : ℕ} (t : ℝ) (S : Matrix (Fin r) (Fin p) ℂ) :
    IsUnit (1 + ((t ^ 2 : ℝ) : ℂ) • (S.conjTranspose * S)).det := by
  let A : Matrix (Fin p) (Fin p) ℂ := 1 + ((t ^ 2 : ℝ) : ℂ) • (S.conjTranspose * S)
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hdot : dotProduct (star v) (A.mulVec v) = 0 := by
      have hv0 : A.mulVec v = 0 := hv
      rw [hv0, dotProduct_zero]
    have hre : (dotProduct (star v) (A.mulVec v)).re =
        (∑ i : Fin p, ‖v i‖ ^ 2) +
        t ^ 2 * (∑ j : Fin r, ‖(S.mulVec v) j‖ ^ 2) := by
      have hexp : dotProduct (star v) (A.mulVec v) =
          dotProduct (star v) v +
          ((t ^ 2 : ℝ) : ℂ) * dotProduct (star (S.mulVec v)) (S.mulVec v) := by
        let c : ℂ := ((t ^ 2 : ℝ) : ℂ)
        change dotProduct (star v) ((1 + c • (S.conjTranspose * S)).mulVec v) =
          dotProduct (star v) v + c * dotProduct (star (S.mulVec v)) (S.mulVec v)
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_conjTranspose, star_star]
      rw [hexp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      · simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
      · congr 1
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hdot, Complex.zero_re] at hre
    have hsum1 : 0 ≤ ∑ i : Fin p, ‖v i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2 : 0 ≤ t ^ 2 * ∑ j : Fin r, ‖(S.mulVec v) j‖ ^ 2 :=
      mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hzero : ∑ i : Fin p, ‖v i‖ ^ 2 = 0 := by linarith
    ext i
    have hi0 : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero i
        (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  exact isUnit_det_of_injective hinj

private lemma isUnit_det_gram_of_injective {r p : ℕ} (S : Matrix (Fin r) (Fin p) ℂ)
    (hS : Function.Injective S.mulVecLin) :
    IsUnit (S.conjTranspose * S).det := by
  let B : Matrix (Fin p) (Fin p) ℂ := S.conjTranspose * S
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hdot : dotProduct (star v) (B.mulVec v) = 0 := by
      have hv0 : B.mulVec v = 0 := hv
      rw [hv0, dotProduct_zero]
    have hre : (dotProduct (star v) (B.mulVec v)).re =
        ∑ j : Fin r, ‖(S.mulVec v) j‖ ^ 2 := by
      have hexp : dotProduct (star v) (B.mulVec v) =
          dotProduct (star (S.mulVec v)) (S.mulVec v) := by
        dsimp [B]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [hexp]
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hdot, Complex.zero_re] at hre
    have hSv : S.mulVec v = 0 := by
      ext j
      have hj0 : ‖(S.mulVec v) j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hre.symm j
          (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    exact hS (by simpa [Matrix.mulVecLin_apply] using hSv)
  exact isUnit_det_of_injective hinj

private lemma hl_woodbury {r p : ℕ} (t : ℝ) (S : Matrix (Fin r) (Fin p) ℂ) :
    1 - hlProj t S = hlOrthComp t S := by
  let c : ℂ := ((t ^ 2 : ℝ) : ℂ)
  let M : Matrix (Fin r) (Fin r) ℂ := 1 + c • (S * S.conjTranspose)
  have hM_unit : IsUnit M.det := by
    have := isUnit_det_one_add_gram t S.conjTranspose
    simpa [M, c, Matrix.conjTranspose_conjTranspose] using this
  have hA_mul : (1 + c • (S.conjTranspose * S)) * hlRegInv t S = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_one_add_gram t S)
  have hprod : M * (1 - hlProj t S) = 1 := by
    change (1 + c • (S * S.conjTranspose)) * (1 - c • (S * hlRegInv t S * S.conjTranspose)) = 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    have hfactor : c • (S * hlRegInv t S * S.conjTranspose) +
        (c * c) • (S * S.conjTranspose * (S * hlRegInv t S * S.conjTranspose)) =
        c • (S * ((1 + c • (S.conjTranspose * S)) * hlRegInv t S) * S.conjTranspose) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      simp only [Matrix.mul_assoc]
    calc
      1 + c • (S * S.conjTranspose) -
          (c • (S * hlRegInv t S * S.conjTranspose) +
            (c * c) • (S * S.conjTranspose * (S * hlRegInv t S * S.conjTranspose)))
          = 1 + c • (S * S.conjTranspose) -
              c • (S * ((1 + c • (S.conjTranspose * S)) * hlRegInv t S) * S.conjTranspose) := by
                rw [hfactor]
      _ = 1 + c • (S * S.conjTranspose) - c • (S * (1 : Matrix (Fin p) (Fin p) ℂ) * S.conjTranspose) := by
            rw [hA_mul]
      _ = 1 := by rw [Matrix.mul_one, add_sub_cancel_right]
  calc
    1 - hlProj t S = (M⁻¹ * M) * (1 - hlProj t S) := by
      rw [Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]
    _ = M⁻¹ * (M * (1 - hlProj t S)) := Matrix.mul_assoc _ _ _
    _ = M⁻¹ := by rw [hprod, Matrix.mul_one]

private lemma continuous_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℂ => A i j) := by
  change Continuous (fun A : Fin m → Fin n → ℂ => A i j)
  exact (continuous_apply j).comp (continuous_apply i)

private lemma continuousAt_matrix_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : IsUnit A.det) :
    ContinuousAt (fun B : Matrix (Fin p) (Fin p) ℂ => B⁻¹) A := by
  have hdet_cont : Continuous (fun B : Matrix (Fin p) (Fin p) ℂ => B.det) := by
    have hfun : (fun B : Matrix (Fin p) (Fin p) ℂ => B.det) =
        fun B => ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℂ) * ∏ i, B (σ i) i := by
      ext B; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_matrix_entry (σ i) i)
  have hadj_cont : Continuous (fun B : Matrix (Fin p) (Fin p) ℂ => B.adjugate) := by
    refine continuous_matrix fun i j => ?_
    have hfun : (fun B : Matrix (Fin p) (Fin p) ℂ => B.adjugate i j) =
        fun B => (B.updateRow j (Pi.single i 1)).det := by
      ext B; exact Matrix.adjugate_apply B i j
    rw [hfun]
    refine hdet_cont.comp (continuous_matrix fun r c => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hr]; exact continuous_matrix_entry r c
  have hinv_eq : (fun B : Matrix (Fin p) (Fin p) ℂ => B⁻¹) =
      fun B => (Ring.inverse B.det) • B.adjugate := funext Matrix.inv_def
  rw [hinv_eq]
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
  have hinv_cont : ContinuousAt (fun B : Matrix (Fin p) (Fin p) ℂ => Ring.inverse B.det) A := by
    have heq : (fun B : Matrix (Fin p) (Fin p) ℂ => Ring.inverse B.det) =
        fun B => (B.det)⁻¹ := by ext B; exact congrFun Ring.inverse_eq_inv' B.det
    rw [heq]
    exact hdet_cont.continuousAt.inv₀ hdet_ne
  exact hinv_cont.smul hadj_cont.continuousAt

private lemma tendsto_matrix_mul_rect {α : Type*} {l_f : Filter α} {m n l : ℕ}
    {f : α → Matrix (Fin m) (Fin n) ℂ} {g : α → Matrix (Fin n) (Fin l) ℂ}
    {A : Matrix (Fin m) (Fin n) ℂ} {B : Matrix (Fin n) (Fin l) ℂ}
    (hf : Tendsto f l_f (nhds A)) (hg : Tendsto g l_f (nhds B)) :
    Tendsto (fun x => f x * g x) l_f (nhds (A * B)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  exact (((continuous_matrix_entry i k).continuousAt.tendsto).comp hf).mul
    (((continuous_matrix_entry k j).continuousAt.tendsto).comp hg)

private lemma continuous_chernClass {r : ℕ} (k : ℕ) :
    Continuous (fun Ω : Matrix (Fin r) (Fin r) ℂ => chernClass k Ω) := by
  have hfun : (fun Ω : Matrix (Fin r) (Fin r) ℂ => chernClass k Ω) =
      fun Ω => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℂ) *
        (∏ i : Fin r, (1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) (σ i) i).coeff k := by
    ext Ω
    unfold chernClass chernPoly
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  -- Prove continuity by induction on the Finset for product polynomial coefficients
  have hcoeff_prod : ∀ (s : Finset (Fin r)) (σ : Equiv.Perm (Fin r)) (j : ℕ),
      Continuous (fun Ω : Matrix (Fin r) (Fin r) ℂ =>
        (∏ i ∈ s, (1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) (σ i) i).coeff j) := by
    intro s σ
    induction s using Finset.induction_on with
    | empty =>
      intro j; simp [Polynomial.coeff_one]; exact continuous_const
    | @insert a s ha ih =>
      intro j
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih p.2)
      rcases p with ⟨p1, p2⟩
      dsimp only
      by_cases h0 : p1 = 0
      · subst h0
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
        exact continuous_const
      · by_cases h1 : p1 = 1
        · subst h1
          have hcf : ∀ Ω : Matrix (Fin r) (Fin r) ℂ,
              ((1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) (σ a) a).coeff 1 = Ω (σ a) a := by
            intro Ω
            simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              smul_eq_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
            split_ifs <;> simp [Polynomial.coeff_one]
          simp_rw [hcf]
          exact continuous_matrix_entry (σ a) a
        · have hcf : ∀ Ω : Matrix (Fin r) (Fin r) ℂ,
              ((1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) (σ a) a).coeff p1 = 0 := by
            intro Ω
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            have hle : ((1 + (Polynomial.X : Polynomial ℂ) • Ω.map Polynomial.C) (σ a) a).natDegree ≤ 1 := by
              simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
                smul_eq_mul]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · split_ifs <;> simp
              · exact Polynomial.natDegree_mul_le.trans (by simp)
            omega
          simp_rw [hcf]
          exact continuous_const
  rw [hfun]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hcoeff_prod Finset.univ σ k)

private lemma hl_limits_off_degeneracy {r k : ℕ} (_hk1 : 1 ≤ k) (hkr : k ≤ r)
    (S dS₁ dS₂ : Matrix (Fin r) (Fin (r - k + 1)) ℂ) (hS : Function.Injective S.mulVecLin) :
    IsUnit (S.conjTranspose * S).det ∧
    Tendsto (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) • hlRegInv t S)
      atTop (nhds (S.conjTranspose * S)⁻¹) ∧
    Tendsto (fun t : ℝ => hlOrthComp t S) atTop (nhds (hlLimitProj S)) ∧
    ∀ j : ℕ, k ≤ j →
      Tendsto (fun t : ℝ => chernClass j (hlCurvature t S dS₁ dS₂)) atTop (nhds 0) := by
  have hB_unit : IsUnit (S.conjTranspose * S).det := isUnit_det_gram_of_injective S hS
  have hreg_lim : Tendsto (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ) • hlRegInv t S)
      atTop (nhds (S.conjTranspose * S)⁻¹) := by
    have hrew : ∀ᶠ t : ℝ in atTop,
        ((t ^ 2 : ℝ) : ℂ) • hlRegInv t S =
          (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (r - k + 1)) (Fin (r - k + 1)) ℂ) +
            S.conjTranspose * S)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      let c : ℂ := ((t ^ 2 : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos ht).ne'
      have hc_inv : c⁻¹ = ((t⁻¹ ^ 2 : ℝ) : ℂ) := by
        dsimp [c]; rw [← Complex.ofReal_inv, inv_pow]
      have hM_eq : (1 + c • (S.conjTranspose * S)) =
          c • (c⁻¹ • (1 : Matrix _ _ ℂ) + S.conjTranspose * S) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      have hU1 : IsUnit (1 + c • (S.conjTranspose * S)).det := isUnit_det_one_add_gram t S
      have hU2 : IsUnit (c⁻¹ • (1 : Matrix _ _ ℂ) + S.conjTranspose * S).det := by
        rw [hM_eq, Matrix.det_smul] at hU1
        exact isUnit_of_mul_isUnit_right hU1
      have hmul : (c⁻¹ • (1 : Matrix _ _ ℂ) + S.conjTranspose * S) * (c • hlRegInv t S) = 1 := by
        rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hM_eq]
        exact Matrix.mul_nonsing_inv _ hU1
      rw [← hc_inv]
      calc
        c • hlRegInv t S =
            ((c⁻¹ • 1 + S.conjTranspose * S)⁻¹ * (c⁻¹ • 1 + S.conjTranspose * S)) *
              (c • hlRegInv t S) := by
            rw [Matrix.nonsing_inv_mul _ hU2, Matrix.one_mul]
        _ = (c⁻¹ • 1 + S.conjTranspose * S)⁻¹ *
              ((c⁻¹ • 1 + S.conjTranspose * S) * (c • hlRegInv t S)) := Matrix.mul_assoc _ _ _
        _ = (c⁻¹ • 1 + S.conjTranspose * S)⁻¹ := by rw [hmul, Matrix.mul_one]
    have harg : Tendsto (fun t : ℝ =>
        (((t⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (r - k + 1)) (Fin (r - k + 1)) ℂ) +
          S.conjTranspose * S)) atTop (nhds (S.conjTranspose * S)) := by
      have h0 : Tendsto (fun t : ℝ => ((t⁻¹ ^ 2 : ℝ) : ℂ)) atTop (nhds (0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
      simpa using (h0.smul_const (1 : Matrix _ _ ℂ)).add tendsto_const_nhds
    exact ((continuousAt_matrix_inv hB_unit).tendsto.comp harg).congr'
      (hrew.mono fun _ h => h.symm)
  have horth_lim : Tendsto (fun t : ℝ => hlOrthComp t S) atTop (nhds (hlLimitProj S)) := by
    have hEq : ∀ t : ℝ, hlOrthComp t S =
        1 - S * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S) * S.conjTranspose := by
      intro t
      rw [← hl_woodbury t S]
      simp only [hlProj, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hEq]
    have h1a : Tendsto (fun t : ℝ => S * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S))
        atTop (nhds (S * (S.conjTranspose * S)⁻¹)) :=
      tendsto_matrix_mul_rect tendsto_const_nhds hreg_lim
    have h1 : Tendsto (fun t : ℝ => S * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S) * S.conjTranspose)
        atTop (nhds (S * (S.conjTranspose * S)⁻¹ * S.conjTranspose)) :=
      tendsto_matrix_mul_rect h1a tendsto_const_nhds
    exact tendsto_const_nhds.sub h1
  refine ⟨hB_unit, hreg_lim, horth_lim, ?_⟩
  intro j hj
  let Ω_inf : Matrix (Fin r) (Fin r) ℂ :=
    dS₁ * (S.conjTranspose * S)⁻¹ * dS₂.conjTranspose * hlLimitProj S
  have hΩ_lim : Tendsto (fun t : ℝ => hlCurvature t S dS₁ dS₂) atTop (nhds Ω_inf) := by
    have hrew : ∀ t : ℝ, hlCurvature t S dS₁ dS₂ =
        dS₁ * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S) * dS₂.conjTranspose * hlOrthComp t S := by
      intro t
      simp only [hlCurvature, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hrew]
    have h1a : Tendsto (fun t : ℝ => dS₁ * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S))
        atTop (nhds (dS₁ * (S.conjTranspose * S)⁻¹)) :=
      tendsto_matrix_mul_rect tendsto_const_nhds hreg_lim
    have h1b : Tendsto (fun t : ℝ => dS₁ * (((t ^ 2 : ℝ) : ℂ) • hlRegInv t S) * dS₂.conjTranspose)
        atTop (nhds (dS₁ * (S.conjTranspose * S)⁻¹ * dS₂.conjTranspose)) :=
      tendsto_matrix_mul_rect h1a tendsto_const_nhds
    exact tendsto_matrix_mul_rect h1b horth_lim
  -- Bound rank of Ω_inf by rank of hlLimitProj S ≤ k - 1 < k
  have hQ_ker : LinearMap.range S.mulVecLin ≤ LinearMap.ker (hlLimitProj S).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    change (hlLimitProj S).mulVec (S.mulVec v) = 0
    rw [Matrix.mulVec_mulVec]
    have hQS : hlLimitProj S * S = 0 := by
      dsimp [hlLimitProj]
      rw [Matrix.sub_mul, Matrix.one_mul]
      calc
        S - S * (S.conjTranspose * S)⁻¹ * S.conjTranspose * S
            = S - S * ((S.conjTranspose * S)⁻¹ * (S.conjTranspose * S)) := by
              simp only [Matrix.mul_assoc]
        _ = S - S * (1 : Matrix (Fin (r - k + 1)) (Fin (r - k + 1)) ℂ) := by
              rw [Matrix.nonsing_inv_mul _ hB_unit]
        _ = 0 := by rw [Matrix.mul_one, sub_self]
    rw [hQS, Matrix.zero_mulVec]
  have hS_rank : Module.finrank ℂ (LinearMap.range S.mulVecLin) = r - k + 1 := by
    have := LinearMap.finrank_range_of_inj hS
    simpa [Module.finrank_fin_fun] using this
  have hQ_rank : Module.finrank ℂ (LinearMap.range (hlLimitProj S).mulVecLin) < k := by
    have hker_ge : Module.finrank ℂ (LinearMap.range S.mulVecLin) ≤
        Module.finrank ℂ (LinearMap.ker (hlLimitProj S).mulVecLin) :=
      Submodule.finrank_mono hQ_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker (hlLimitProj S).mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    omega
  have hΩ_rank : Module.finrank ℂ (LinearMap.range Ω_inf.mulVecLin) < k := by
    let W : Matrix (Fin r) (Fin r) ℂ := dS₁ * (S.conjTranspose * S)⁻¹ * dS₂.conjTranspose
    have hcomp : Ω_inf.mulVecLin = W.mulVecLin.comp (hlLimitProj S).mulVecLin := by
      ext v; simp [Ω_inf, W, Matrix.mulVec_mulVec]
    rw [hcomp, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans_lt hQ_rank
  have hc_zero : chernClass j Ω_inf = 0 :=
    chernClass_eq_zero_of_finrank_lt Ω_inf hΩ_rank j hj
  rw [← hc_zero]
  exact (continuous_chernClass j).continuousAt.tendsto.comp hΩ_lim

/-! ### Section 4: Harvey-Lawson / Mathai-Quillen `c_k` density & weak-* Dirac limit (Q3) -/

private lemma integral_pow_mul_exp_neg (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u) = (Nat.factorial k : ℝ) := by
  have hgamma := Real.Gamma_eq_integral (s := (k + 1 : ℝ)) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hgamma
  have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
      Real.exp (-u) * u ^ (((k + 1 : ℝ) - 1)) = u ^ k * Real.exp (-u) := by
    intro u hu
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [← setIntegral_congr_fun measurableSet_Ioi hrew, ← hgamma]

private lemma lintegral_pow_mul_exp_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ k * Real.exp (-(a * u))) =
      ENNReal.ofReal ((Nat.factorial k : ℝ) / a ^ (k + 1)) := by
  have hchange : ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-(a * u)) =
      (Nat.factorial k : ℝ) / a ^ (k + 1) := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun w : ℝ => (w / a) ^ k * Real.exp (-w)) (0 : ℝ) ha
    simp only [mul_zero] at hsub
    have hlhs : ∀ u : ℝ, (a * u / a) ^ k * Real.exp (-(a * u)) = u ^ k * Real.exp (-(a * u)) := by
      intro u; rw [mul_div_cancel_left₀ u ha.ne']
    simp_rw [hlhs] at hsub
    rw [hsub, smul_eq_mul]
    have hfun : (fun w : ℝ => (w / a) ^ k * Real.exp (-w)) =
        fun w => (1 / a ^ k) * (w ^ k * Real.exp (-w)) := by
      ext w; rw [div_pow]; ring
    rw [hfun, integral_const_mul, integral_pow_mul_exp_neg k]
    rw [pow_succ]
    field_simp [ha.ne']
  have hint : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-(a * u))) (Set.Ioi 0) volume := by
    have hbase : IntegrableOn (fun w : ℝ => w ^ k * Real.exp (-w)) (Set.Ioi 0) volume := by
      have hlim : Tendsto (fun w : ℝ => w ^ k * Real.exp (-(w / 2))) atTop (nhds 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        have hrew : (fun w : ℝ => w ^ k * Real.exp (-(w / 2))) =
            fun w => (2 : ℝ) ^ k * ((w / 2) ^ k * Real.exp (-(w / 2))) := by
          ext w; rw [div_pow]; field_simp
        rw [hrew]
        simpa using h1.const_mul ((2 : ℝ) ^ k)
      obtain ⟨R, hR⟩ := (eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)))
      let R' : ℝ := max R 0
      have hcont : ContinuousOn (fun w : ℝ => w ^ k * Real.exp (-(w / 2))) (Set.Icc 0 R') :=
        ((continuous_pow k).mul (Real.continuous_exp.comp
          (continuous_id.div_const 2).neg)).continuousOn
      obtain ⟨M, hM⟩ := (isCompact_Icc.exists_bound_of_continuousOn hcont)
      let B : ℝ := max M 1
      have hdom : IntegrableOn (fun w : ℝ => B * Real.exp (-(1 / 2) * w)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul B
      refine hdom.mono' (((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      have hw0 : 0 ≤ w := (Set.mem_Ioi.mp hw).le
      have hsplit : w ^ k * Real.exp (-w) = (w ^ k * Real.exp (-(w / 2))) * Real.exp (-(1 / 2) * w) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw0 k) (Real.exp_pos _).le), hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      by_cases hleR : w ≤ R'
      · have hb := hM w ⟨hw0, hleR⟩
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw0 k) (Real.exp_pos _).le)] at hb
        exact hb.trans (le_max_left _ _)
      · have hge : R ≤ w := (le_max_left R 0).trans (not_le.mp hleR).le
        have hb := Metric.mem_ball.mp (hR w hge)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hw0 k) (Real.exp_pos _).le)] at hb
        exact hb.le.trans (le_max_right _ _)
    have hsub : IntegrableOn (fun w : ℝ => (1 / a ^ k) * (w ^ k * Real.exp (-w)))
        (Set.Ioi 0) volume := hbase.const_mul _
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun w : ℝ => (1 / a ^ k) * (w ^ k * Real.exp (-w))) 0 ha).mpr (by simpa using hsub)
    refine hcomp.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    rw [mul_pow]
    field_simp [ha.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le k) (Real.exp_pos _).le), hchange]

private lemma lintegral_hlChernDensity (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : Fin (2 * k) → ℝ, ENNReal.ofReal (hlChernDensity k t z) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep1 : ∀ z : Fin (2 * k) → ℝ,
      ENNReal.ofReal (hlChernDensity k t z) =
        ENNReal.ofReal (t ^ (2 * k) / Real.pi ^ k) *
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ k * Real.exp (-((1 + t ^ 2 * sqNorm z) * u))) := by
    intro z
    have ha : 0 < 1 + t ^ 2 * sqNorm z := by
      have := mul_nonneg (sq_nonneg t) (sqNorm_nonneg z); linarith
    rw [lintegral_pow_mul_exp_neg k ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold hlChernDensity
    field_simp [(pow_pos hpi k).ne', (pow_pos ha (k + 1)).ne']
  simp_rw [hstep1]
  rw [lintegral_const_mul' _ _ (by simp)]
  have hmeas : AEMeasurable
      (fun p : (Fin (2 * k) → ℝ) × ℝ =>
        ENNReal.ofReal (p.2 ^ k * Real.exp (-((1 + t ^ 2 * sqNorm p.1) * p.2))))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hc : Continuous (fun p : (Fin (2 * k) → ℝ) × ℝ =>
        p.2 ^ k * Real.exp (-((1 + t ^ 2 * sqNorm p.1) * p.2))) := by
      have hsq : Continuous (fun x : Fin (2 * k) → ℝ => sqNorm x) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
      exact (continuous_snd.pow k).mul
        (Real.continuous_exp.comp (((continuous_const.add
          (continuous_const.mul (hsq.comp continuous_fst))).mul continuous_snd).neg))
    exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
  rw [MeasureTheory.lintegral_lintegral_swap hmeas]
  have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫⁻ z : Fin (2 * k) → ℝ,
        ENNReal.ofReal (u ^ k * Real.exp (-((1 + t ^ 2 * sqNorm z) * u))) =
        ENNReal.ofReal ((Real.pi ^ k / t ^ (2 * k)) * Real.exp (-u)) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hsplit : ∀ z : Fin (2 * k) → ℝ,
        u ^ k * Real.exp (-((1 + t ^ 2 * sqNorm z) * u)) =
          (u ^ k * Real.exp (-u)) * Real.exp (-(u * t ^ 2) * sqNorm z) := by
      intro z
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [hsplit]
    have hint : Integrable (fun z : Fin (2 * k) → ℝ =>
        (u ^ k * Real.exp (-u)) * Real.exp (-(u * t ^ 2) * sqNorm z)) :=
      (integrable_exp_neg_sqNorm (2 * k) (mul_pos hu_pos (sq_pos_of_pos ht))).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (pow_nonneg hu_pos.le k) (Real.exp_pos _).le)
        (Real.exp_pos _).le)]
    congr 1
    rw [integral_const_mul, integral_exp_neg_sqNorm (2 * k) (mul_pos hu_pos (sq_pos_of_pos ht))]
    rw [pow_mul, Real.sq_sqrt (div_nonneg hpi.le (mul_pos hu_pos (sq_pos_of_pos ht)).le),
      div_pow, mul_pow, ← pow_mul, mul_comm 2 k]
    field_simp [(pow_pos hu_pos k).ne', (pow_pos ht (2 * k)).ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have heq : (fun u : ℝ => ENNReal.ofReal ((Real.pi ^ k / t ^ (2 * k)) * Real.exp (-u))) =
      fun u => ENNReal.ofReal (Real.pi ^ k / t ^ (2 * k)) * ENNReal.ofReal (Real.exp (-u)) := by
    ext u; exact ENNReal.ofReal_mul (by positivity)
  rw [heq, lintegral_const_mul' _ _ (by simp), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hcancel : (t ^ (2 * k) / Real.pi ^ k) * (Real.pi ^ k / t ^ (2 * k)) = 1 := by
    field_simp [(pow_pos hpi k).ne', (pow_pos ht (2 * k)).ne']
  rw [hcancel, ENNReal.ofReal_one, one_mul]
  have h0 := lintegral_pow_mul_exp_neg 0 zero_lt_one
  simpa using h0

private lemma integrable_hlChernDensity (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (hlChernDensity k t) := by
  have hc : Continuous (hlChernDensity k t) := by
    unfold hlChernDensity sqNorm
    have hsq : Continuous (fun z : Fin (2 * k) → ℝ => ∑ i : Fin (2 * k), (z i) ^ 2) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    refine continuous_const.div (continuous_const.mul ((continuous_const.add
      (continuous_const.mul hsq)).pow (k + 1))) fun z => ?_
    have h1 : 0 < 1 + t ^ 2 * ∑ i : Fin (2 * k), (z i) ^ 2 := by
      have : 0 ≤ t ^ 2 * ∑ i : Fin (2 * k), (z i) ^ 2 :=
        mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    exact (mul_pos (pow_pos Real.pi_pos k) (pow_pos h1 (k + 1))).ne'
  have hnn : ∀ z, 0 ≤ hlChernDensity k t z := fun z => by
    unfold hlChernDensity
    have h1 : 0 < 1 + t ^ 2 * sqNorm z := by linarith [mul_nonneg (sq_nonneg t) (sqNorm_nonneg z)]
    exact div_nonneg (by positivity) (mul_nonneg (pow_nonneg Real.pi_pos.le k) (pow_nonneg h1.le _))
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hrew : (fun z => ‖hlChernDensity k t z‖ₑ) = fun z => ENNReal.ofReal (hlChernDensity k t z) := by
    ext z
    rw [← ofReal_norm, Real.norm_of_nonneg (hnn z)]
  rw [hrew, lintegral_hlChernDensity k ht]
  exact ENNReal.one_lt_top

private lemma integral_hlChernDensity (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ z : Fin (2 * k) → ℝ, hlChernDensity k t z = 1 := by
  have hnn : ∀ z, 0 ≤ hlChernDensity k t z := fun z => by
    unfold hlChernDensity
    have h1 : 0 < 1 + t ^ 2 * sqNorm z := by linarith [mul_nonneg (sq_nonneg t) (sqNorm_nonneg z)]
    exact div_nonneg (by positivity) (mul_nonneg (pow_nonneg Real.pi_pos.le k) (pow_nonneg h1.le _))
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_hlChernDensity k ht)
    (Eventually.of_forall hnn)
  rw [lintegral_hlChernDensity k ht] at h
  have hnonneg : 0 ≤ ∫ z : Fin (2 * k) → ℝ, hlChernDensity k t z :=
    integral_nonneg hnn
  have h1 : ENNReal.ofReal (∫ z : Fin (2 * k) → ℝ, hlChernDensity k t z) = ENNReal.ofReal 1 := by
    simpa using h
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp h1

private lemma hlChernDensity_transgression {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (z : Fin (2 * k) → ℝ) :
    deriv (fun s => hlChernDensity k s z) t =
      ∑ j : Fin (2 * k),
        deriv (fun u => hlTransgression k t (Function.update z j u) j) (z j) := by
  have hpi : Real.pi ^ k ≠ 0 := (pow_pos Real.pi_pos k).ne'
  let D : ℝ := 1 + t ^ 2 * sqNorm z
  have hD_pos : 0 < D := by dsimp [D]; linarith [mul_nonneg (sq_nonneg t) (sqNorm_nonneg z)]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hnum_d : HasDerivAt (fun s : ℝ => (Nat.factorial k : ℝ) * s ^ (2 * k))
      ((Nat.factorial k : ℝ) * ((2 * k : ℕ) * t ^ (2 * k - 1))) t := by
    simpa [mul_assoc] using (hasDerivAt_pow (2 * k) t).const_mul (Nat.factorial k : ℝ)
  have hden_d : HasDerivAt (fun s : ℝ => Real.pi ^ k * (1 + s ^ 2 * sqNorm z) ^ (k + 1))
      (Real.pi ^ k * ((k + 1 : ℕ) * D ^ k * (2 * t * sqNorm z))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * sqNorm z) (2 * t * sqNorm z) t := by
      simpa using ((hasDerivAt_pow 2 t).mul_const (sqNorm z)).const_add 1
    simpa [D, mul_assoc] using (h1.pow (k + 1)).const_mul (Real.pi ^ k)
  have hlhs_d := hnum_d.div hden_d (mul_ne_zero hpi (pow_ne_zero (k + 1) hD_ne))
  have hfun_hl : (fun s => hlChernDensity k s z) =
      (fun s => (Nat.factorial k : ℝ) * s ^ (2 * k)) /
        (fun s => Real.pi ^ k * (1 + s ^ 2 * sqNorm z) ^ (k + 1)) := by
    ext s; rfl
  rw [hfun_hl, hlhs_d.deriv]
  have hrhs_term : ∀ j : Fin (2 * k),
      deriv (fun u => hlTransgression k t (Function.update z j u) j) (z j) =
        ((Nat.factorial k : ℝ) * t ^ (2 * k - 1)) / (Real.pi ^ k * D ^ (k + 2)) *
          (D - 2 * ((k : ℝ) + 1) * t ^ 2 * (z j) ^ 2) := by
    intro j
    have hfun : (fun u => hlTransgression k t (Function.update z j u) j) =
        fun u => (((Nat.factorial k : ℝ) * t ^ (2 * k - 1)) / Real.pi ^ k) *
          (((id : ℝ → ℝ) / ((fun u : ℝ => 1 + t ^ 2 * sqNorm (Function.update z j u)) ^ (k + 1)) : ℝ → ℝ) u) := by
      ext u
      unfold hlTransgression
      rw [Function.update_self]
      simp only [Pi.div_apply, Pi.pow_apply, id_eq, div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    have hden_u := (((hasDerivAt_sqNorm_update z j).const_mul (t ^ 2)).const_add 1).pow (k + 1)
    have hdiv_u := (hasDerivAt_id (z j)).div hden_u
      (by simpa [D, Function.update_eq_self] using pow_ne_zero (k + 1) hD_ne)
    rw [(hdiv_u.const_mul (((Nat.factorial k : ℝ) * t ^ (2 * k - 1)) / Real.pi ^ k)).deriv]
    simp only [Pi.pow_apply, Function.update_eq_self, id_eq, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hDeq : 1 + t ^ 2 * sqNorm z = D := rfl
    simp only [hDeq]
    rw [show D ^ (k + 1) = D ^ k * D from pow_succ D k,
        show D ^ (k + 2) = D ^ k * D ^ 2 by rw [pow_add]]
    field_simp [hpi, hD_ne]
  simp_rw [hrhs_term, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change _ = ((Nat.factorial k : ℝ) * t ^ (2 * k - 1)) / (Real.pi ^ k * D ^ (k + 2)) *
    ((2 * k : ℕ) * D - 2 * ((k : ℝ) + 1) * t ^ 2 * sqNorm z)
  have h2k : 2 * k = (2 * k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpow_t : t ^ (2 * k) = t ^ (2 * k - 1) * t := by conv_lhs => rw [h2k, pow_succ]
  rw [hpow_t]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  have hD1 : D ^ (k + 1) = D ^ k * D := pow_succ D k
  have hD2 : D ^ (k + 2) = D ^ k * D ^ 2 := by rw [pow_add]
  dsimp [D] at hD_ne ⊢
  field_simp [hpi, hD_ne]
  ring

private lemma hlChernDensity_tendsto_zero_right {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 * k) → ℝ) :
    Tendsto (fun t => hlChernDensity k t z) (𝓝[>] 0) (nhds 0) := by
  have hnum : Tendsto (fun t : ℝ => (Nat.factorial k : ℝ) * t ^ (2 * k)) (𝓝[>] 0) (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (2 * k)) (𝓝[>] 0) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (2 * k)) (𝓝 0) (nhds ((0 : ℝ) ^ (2 * k))) :=
        (continuous_pow (2 * k)).continuousAt.tendsto
      rw [zero_pow (by omega)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul (Nat.factorial k : ℝ)
  have hden : Tendsto (fun t : ℝ => Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1))
      (𝓝[>] 0) (nhds (Real.pi ^ k)) := by
    have hc : Continuous (fun t : ℝ => Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1)) :=
      continuous_const.mul ((continuous_const.add ((continuous_pow 2).mul continuous_const)).pow _)
    have h0 : Tendsto (fun t : ℝ => Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (nhds (Real.pi ^ k * (1 + (0 : ℝ) ^ 2 * sqNorm z) ^ (k + 1))) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0
  have hq := hnum.div hden (pow_pos Real.pi_pos k).ne'
  rw [zero_div] at hq
  exact hq

private lemma hlChernDensity_tendsto_zero_atTop {k : ℕ} (_hk : 1 ≤ k)
    {z : Fin (2 * k) → ℝ} (hz : z ≠ 0) :
    Tendsto (fun t => hlChernDensity k t z) atTop (nhds 0) := by
  have hsq : 0 < sqNorm z := sqNorm_pos_of_ne_zero hz
  let C : ℝ := (Nat.factorial k : ℝ) / (Real.pi ^ k * (sqNorm z) ^ (k + 1))
  have hbound : ∀ᶠ t : ℝ in atTop,
      0 ≤ hlChernDensity k t z ∧ hlChernDensity k t z ≤ C * (t ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold hlChernDensity
    have h1 : 0 < 1 + t ^ 2 * sqNorm z := by linarith [mul_nonneg (sq_nonneg t) hsq.le]
    refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
    have hle : (t ^ 2 * sqNorm z) ^ (k + 1) ≤ (1 + t ^ 2 * sqNorm z) ^ (k + 1) := by
      gcongr; linarith
    have hden_le : Real.pi ^ k * (t ^ 2 * sqNorm z) ^ (k + 1) ≤
        Real.pi ^ k * (1 + t ^ 2 * sqNorm z) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hle (pow_nonneg Real.pi_pos.le k)
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ) * t ^ (2 * k))
      (mul_pos (pow_pos Real.pi_pos k) (pow_pos (mul_pos (sq_pos_of_pos ht) hsq) (k + 1))) hden_le
    refine hdiv.trans_eq ?_
    dsimp [C]
    rw [mul_pow, pow_succ (t ^ 2), ← pow_mul]
    field_simp [(pow_pos Real.pi_pos k).ne', (pow_pos hsq (k + 1)).ne', ht.ne']
  have h0 : Tendsto (fun t : ℝ => C * (t ^ 2)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private lemma hlChernDensity_weak_dirac {k : ℕ} (_hk : 1 ≤ k)
    (φ : (Fin (2 * k) → ℝ) → ℝ) (C : ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∀ z, |φ z| ≤ C) :
    Tendsto (fun t => ∫ z : Fin (2 * k) → ℝ, φ z * hlChernDensity k t z)
      atTop (nhds (φ 0)) := by
  have hscale : ∀ t : ℝ, 0 < t →
      ∫ z : Fin (2 * k) → ℝ, φ z * hlChernDensity k t z =
        ∫ w : Fin (2 * k) → ℝ, φ (t⁻¹ • w) * hlChernDensity k 1 w := by
    intro t ht
    have hsub := Measure.integral_comp_smul (μ := (volume : Measure (Fin (2 * k) → ℝ)))
      (f := fun z : Fin (2 * k) → ℝ => φ z * hlChernDensity k t z) t⁻¹
    rw [show Module.finrank ℝ (Fin (2 * k) → ℝ) = 2 * k by simp, inv_pow, inv_inv, abs_pow,
      abs_of_pos ht] at hsub
    have ht_ne : t ^ (2 * k) ≠ 0 := (pow_pos ht (2 * k)).ne'
    have hmul : ∫ z : Fin (2 * k) → ℝ, φ z * hlChernDensity k t z =
        (t ^ (2 * k))⁻¹ * ∫ w : Fin (2 * k) → ℝ, φ (t⁻¹ • w) * hlChernDensity k t (t⁻¹ • w) := by
      rw [hsub, smul_eq_mul, inv_mul_cancel_left₀ ht_ne]
    rw [hmul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    unfold hlChernDensity
    rw [sqNorm_smul]
    have hsq : t ^ 2 * ((t⁻¹) ^ 2 * sqNorm w) = (1 : ℝ) ^ 2 * sqNorm w := by
      field_simp [ht.ne']
    rw [hsq, one_pow]
    field_simp [ht.ne']
    ring
  have hlim_eq : φ 0 = ∫ w : Fin (2 * k) → ℝ, φ 0 * hlChernDensity k 1 w := by
    rw [integral_const_mul, integral_hlChernDensity k zero_lt_one, mul_one]
  have hdom : Tendsto (fun t : ℝ => ∫ w : Fin (2 * k) → ℝ, φ (t⁻¹ • w) * hlChernDensity k 1 w)
      atTop (nhds (φ 0)) := by
    rw [hlim_eq]
    have hnn : ∀ w, 0 ≤ hlChernDensity k 1 w := fun w => by
      unfold hlChernDensity
      have h1 : 0 < 1 + (1 : ℝ) ^ 2 * sqNorm w := by linarith [sqNorm_nonneg w]
      exact div_nonneg (by positivity) (by positivity)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w => max C 0 * hlChernDensity k 1 w) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      exact ((hφ_cont.comp (continuous_const_smul t⁻¹)).aestronglyMeasurable).mul
        (integrable_hlChernDensity k zero_lt_one).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn w)]
      exact mul_le_mul_of_nonneg_right ((hφ_bd _).trans (le_max_left _ _)) (hnn w)
    · exact (integrable_hlChernDensity k zero_lt_one).const_mul _
    · refine Eventually.of_forall fun w => ?_
      have htw : Tendsto (fun t : ℝ => t⁻¹ • w) atTop (nhds (0 : Fin (2 * k) → ℝ)) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
        rwa [zero_smul] at h
      exact (hφ_cont.continuousAt.tendsto.comp htw).mul_const (hlChernDensity k 1 w)
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hscale t ht).symm

end OMA_mo_19730_proof

theorem OMA.solution : type_of% @OMA.S_mo_19730.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    exact ⟨fun _ ht => OMA_mo_19730_proof.integral_mqDensity m ht,
      fun _ ht x => OMA_mo_19730_proof.mqDensity_transgression hm ht x,
      fun _ hx => OMA_mo_19730_proof.mqDensity_tendsto_zero hx⟩
  · intro m hm U s x₀ hU_open hU_conn hs_cd hs_inj hx₀ hs₀ hdet_ne φ C hφ_cont hφ_bd
    exact OMA_mo_19730_proof.local_poincare_hopf hm U s x₀ hU_open hU_conn hs_cd hs_inj hx₀ hs₀
      hdet_ne φ C hφ_cont hφ_bd
  · refine ⟨fun r k Ω P hP => OMA_mo_19730_proof.chernClass_conj Ω P hP,
      fun r k Ω hrank j hj => OMA_mo_19730_proof.chernClass_eq_zero_of_finrank_lt Ω hrank j hj,
      fun r p t S dS₁ dS₂ => ?_,
      fun r k hk1 hkr S dS₁ dS₂ hS =>
        OMA_mo_19730_proof.hl_limits_off_degeneracy hk1 hkr S dS₁ dS₂ hS⟩
    refine ⟨OMA_mo_19730_proof.isUnit_det_one_add_gram t S, ?_,
      OMA_mo_19730_proof.hl_woodbury t S, ?_, ?_⟩
    · simpa [Matrix.conjTranspose_conjTranspose] using
        OMA_mo_19730_proof.isUnit_det_one_add_gram t S.conjTranspose
    · simp [OMA.S_mo_19730.hlProj]
    · simp [OMA.S_mo_19730.hlCurvature]
  · intro k hk
    exact ⟨fun _ ht => OMA_mo_19730_proof.integral_hlChernDensity k ht,
      fun _ ht z => OMA_mo_19730_proof.hlChernDensity_transgression hk ht z,
      fun z => OMA_mo_19730_proof.hlChernDensity_tendsto_zero_right hk z,
      fun _ hz => OMA_mo_19730_proof.hlChernDensity_tendsto_zero_atTop hk hz,
      fun φ C hφ_cont hφ_bd => OMA_mo_19730_proof.hlChernDensity_weak_dirac hk φ C hφ_cont hφ_bd⟩
