import OMAStatements.S_mo_344237_c2
import Mathlib

namespace OMA.P_mo_344237_c2

open Set Filter Topology MeasureTheory

/-- Fixed point of a small integral operator. -/
theorem fix {n : ℕ} {a b : ℝ} (hab : a ≤ b) (K : Fin n → ℝ → ℝ → ℝ)
    (B : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (hB : ContinuousOn B (Icc a b))
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ s ∈ Icc a b, ‖B s‖ ≤ C)
    (hKm : ∀ j t, Measurable (K j t))
    (hK1 : ∀ j, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |K j t s| ≤ 1)
    (hKint : ∀ j, ∀ t ∈ Icc a b, C * ∫ s in a..b, |K j t s| ≤ 1 / 2)
    (hKc : ∀ j, ∀ t₀ ∈ Icc a b, ∀ s ∈ Ioc a b, s ≠ t₀ →
      ContinuousWithinAt (fun t => K j t s) (Icc a b) t₀)
    (g : ℝ → Fin n → ℂ) (hg : ContinuousOn g (Icc a b)) :
    ∃ z : ℝ → Fin n → ℂ, ContinuousOn z (Icc a b) ∧ ∀ t ∈ Icc a b, ∀ j,
      z t j = g t j + ∫ s in a..b, (K j t s : ℂ) * B s (z s) j := by
  have hu : uIoc a b = Ioc a b := uIoc_of_le hab
  -- the integrand
  have hBz : ∀ z : C(Icc a b, Fin n → ℂ), ContinuousOn (fun s => B s (IccExtend hab z s)) (Icc a b) := by
    intro z
    exact hB.clm_apply (z.continuous.Icc_extend').continuousOn
  have hbd : ∀ z : C(Icc a b, Fin n → ℂ), ∀ s ∈ Icc a b, ∀ j, ‖B s (IccExtend hab z s) j‖ ≤ C * ‖z‖ := by
    intro z s hs j
    refine (norm_le_pi_norm _ j).trans ((B s).le_opNorm _ |>.trans ?_)
    refine mul_le_mul (hC s hs) ?_ (norm_nonneg _) hC0
    exact z.norm_coe_le_norm _
  have hKmeas : ∀ j t, AEStronglyMeasurable (fun s => (K j t s : ℂ)) (volume.restrict (uIoc a b)) :=
    fun j t => (Complex.measurable_ofReal.comp (hKm j t)).aestronglyMeasurable
  have hmeas : ∀ z : C(Icc a b, Fin n → ℂ), ∀ j t, AEStronglyMeasurable
      (fun s => (K j t s : ℂ) * B s (IccExtend hab z s) j) (volume.restrict (uIoc a b)) := by
    intro z j t
    refine (hKmeas j t).mul ?_
    rw [hu]
    exact (((continuous_apply j).comp_continuousOn (hBz z)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hKab : ∀ j, ∀ t ∈ Icc a b, IntervalIntegrable (fun s => |K j t s|) volume a b := by
    intro j t ht
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ((hKm j t).abs.aestronglyMeasurable) ?_
    rw [hu]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    simpa using hK1 j t ht s (Ioc_subset_Icc_self hs)
  have hint : ∀ z : C(Icc a b, Fin n → ℂ), ∀ j, ∀ t ∈ Icc a b, IntervalIntegrable
      (fun s => (K j t s : ℂ) * B s (IccExtend hab z s) j) volume a b := by
    intro z j t ht
    refine (intervalIntegrable_const (c := C * ‖z‖)).mono_fun (hmeas z j t) ?_
    rw [hu]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have h1 := hK1 j t ht s (Ioc_subset_Icc_self hs)
    have h2 := hbd z s (Ioc_subset_Icc_self hs) j
    have h3 : 0 ≤ C * ‖z‖ := by positivity
    change ‖(K j t s : ℂ) * B s (IccExtend hab z s) j‖ ≤ ‖C * ‖z‖‖
    rw [Real.norm_of_nonneg h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ 1 * (C * ‖z‖) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hcont : ∀ z : C(Icc a b, Fin n → ℂ), ContinuousOn
      (fun t j => g t j + ∫ s in a..b, (K j t s : ℂ) * B s (IccExtend hab z s) j) (Icc a b) := by
    intro z
    refine continuousOn_pi.2 fun j => ((continuous_apply j).comp_continuousOn hg).add ?_
    intro t₀ ht₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C * ‖z‖)
      (Eventually.of_forall fun t => hmeas z j t) ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun s hs => ?_
      rw [hu] at hs
      have h1 := hK1 j t ht s (Ioc_subset_Icc_self hs)
      have h2 := hbd z s (Ioc_subset_Icc_self hs) j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * (C * ‖z‖) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · have : ∀ᵐ s : ℝ, s ≠ t₀ := by
        simp [ae_iff]
      filter_upwards [this] with s hs hs'
      rw [hu] at hs'
      exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (hKc j t₀ ht₀ s hs' hs)).mul continuousWithinAt_const
  let T : C(Icc a b, Fin n → ℂ) → C(Icc a b, Fin n → ℂ) := fun z =>
    ⟨fun t j => g t j + ∫ s in a..b, (K j t s : ℂ) * B s (IccExtend hab z s) j,
      continuousOn_iff_continuous_domRestrict.1 (hcont z)⟩
  have hT : ContractingWith (1/2) T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    rintro ⟨t, ht⟩
    refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
    change dist (g t j + _) (g t j + _) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hint z j t ht) (hint w j t ht)]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => |K j t s| * (C * ‖z - w‖)) hab
      (Eventually.of_forall fun s hs => ?_) ((hKab j t ht).mul_const _)).trans ?_
    · have h2 := hbd (z - w) s (Ioc_subset_Icc_self hs) j
      have h3 : (K j t s : ℂ) * B s (IccExtend hab z s) j - (K j t s : ℂ) * B s (IccExtend hab w s) j
          = (K j t s : ℂ) * B s (IccExtend hab (z - w : C(Icc a b, Fin n → ℂ)) s) j := by
        have : IccExtend hab (z - w : C(Icc a b, Fin n → ℂ)) s
          = IccExtend hab z s - IccExtend hab w s := rfl
        rw [this, map_sub, Pi.sub_apply, mul_sub]
      rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    · rw [intervalIntegral.integral_mul_const, dist_eq_norm]
      have := hKint j t ht
      have h0 := norm_nonneg (z - w)
      push_cast
      nlinarith
  let z₀ : C(Icc a b, Fin n → ℂ) := ContractingWith.fixedPoint T hT
  refine ⟨IccExtend hab z₀, (ContinuousMap.continuous _).Icc_extend'.continuousOn, ?_⟩
  intro t ht j
  have h := hT.fixedPoint_isFixedPt
  have h2 := congrArg (fun z : C(Icc a b, Fin n → ℂ) => z ⟨t, ht⟩ j) h
  rw [IccExtend_of_mem hab _ ht]
  exact h2.symm

/-- Forward existence for a linear equation on a compact interval. -/
theorem forward {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (B : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (hB : ContinuousOn B (Icc a b)) (x₀ : Fin n → ℂ) :
    ∃ y : ℝ → Fin n → ℂ, y a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivAt y (B t (y t)) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
  set κ : ℝ := 2 * C + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  let K : Fin n → ℝ → ℝ → ℝ := fun _ t s => if s < t then Real.exp (-κ * (t - s)) else 0
  have hsplit : ∀ t ∈ Icc a b, ∀ h : ℝ → ℂ,
      ∫ s in a..b, (if s < t then h s else 0) = ∫ s in a..t, h s := by
    intro t ht h
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le ht.1,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [this] with s hs
    simp only [indicator, mem_Ioc]
    have := ht.2
    rcases lt_or_gt_of_ne hs with h1 | h1
    · have : s ≤ b := by linarith
      simp [h1, h1.le, this]
    · simp [not_lt.2 h1.le, not_le.2 h1]
  obtain ⟨z, hz, hz2⟩ := fix hab K B hB C hC0 hC
    (fun j t => Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
    (by
      intro j t ht s hs
      simp only [K]
      split_ifs with h
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith
      · simp)
    (by
      intro j t ht
      have h1 : ∫ s in a..b, |K j t s| = ∫ s in a..t, Real.exp (-κ * (t - s)) := by
        have h := hsplit t ht (fun s => ((Real.exp (-κ * (t - s)) : ℝ) : ℂ))
        rw [intervalIntegral.integral_ofReal] at h
        rw [← Complex.ofReal_inj, ← h, ← intervalIntegral.integral_ofReal]
        congr 1
        ext s
        simp only [K]
        split_ifs <;> simp [abs_of_pos (Real.exp_pos _)]
      have h2 : ∫ s in a..t, Real.exp (-κ * (t - s)) = 1 / κ - Real.exp (-κ * (t - a)) / κ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => Real.exp (-κ * (t - s)) / κ)]
        · simp
        · intro s _
          have : HasDerivAt (fun s => -κ * (t - s)) (-κ * (0 - 1)) s :=
            ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-κ)
          have := this.exp.div_const κ
          have e : -κ * (0 - 1) / κ = 1 := by
            rw [div_eq_one_iff_eq hκ0.ne']; ring
          rwa [mul_div_assoc, e, mul_one] at this
        · exact (by fun_prop : Continuous fun s => Real.exp (-κ * (t - s))).intervalIntegrable _ _
      rw [h1, h2]
      have h3 : 0 < Real.exp (-κ * (t - a)) / κ := by positivity
      have h4 : C * (1 / κ) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hκ0 (by norm_num)]
        linarith
      nlinarith)
    (by
      intro j t₀ ht₀ s hs hst
      refine ContinuousAt.continuousWithinAt ?_
      rcases lt_or_gt_of_ne hst with h | h
      · have : ContinuousAt (fun t => Real.exp (-κ * (t - s))) t₀ := by fun_prop
        refine this.congr ?_
        filter_upwards [lt_mem_nhds h] with t ht
        simp [K, ht]
      · refine (continuousAt_const (y := (0:ℝ))).congr ?_
        filter_upwards [gt_mem_nhds h] with t ht
        simp [K, not_lt.2 (le_of_lt ht)])
    (fun t j => (Real.exp (-κ * (t - a)) : ℂ) * x₀ j) (by fun_prop)
  -- undo the weight
  let w : ℝ → Fin n → ℂ := fun t => (Real.exp (κ * (t - a)) : ℂ) • z t
  have hw : ContinuousOn w (Icc a b) := by
    exact ContinuousOn.smul (f := fun t => (Real.exp (κ * (t - a)) : ℂ)) (by fun_prop) hz
  have hh : ContinuousOn (fun s => B s (w s)) (Icc a b) := hB.clm_apply hw
  have hhe : Continuous (IccExtend hab ((Icc a b).domRestrict (fun s => B s (w s)))) :=
    (continuousOn_iff_continuous_domRestrict.1 hh).Icc_extend'
  set h := IccExtend hab ((Icc a b).domRestrict (fun s => B s (w s))) with hhdef
  have hhval : ∀ s ∈ Icc a b, h s = B s (w s) := by
    intro s hs
    rw [hhdef, IccExtend_of_mem hab _ hs]
    rfl
  let y : ℝ → Fin n → ℂ := fun t j => x₀ j + ∫ s in a..t, h s j
  have hyw : ∀ t ∈ Icc a b, y t = w t := by
    intro t ht
    ext j
    simp only [y, w, Pi.smul_apply, smul_eq_mul]
    rw [hz2 t ht j]
    have e1 : ∀ s, ((K j t s : ℝ) : ℂ) * B s (z s) j
        = if s < t then ((Real.exp (-κ * (t - s)) : ℝ) : ℂ) * B s (z s) j else 0 := by
      intro s
      simp only [K]
      split_ifs <;> simp
    simp_rw [e1]
    rw [hsplit t ht, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · simp
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hhval s ⟨hs.1, hs.2.trans ht.2⟩]
      simp only [w, map_smul, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring_nf
  refine ⟨y, by ext j; simp [y], fun t ht => ?_⟩
  rw [hyw t ht, ← hhval t ht]
  refine hasDerivAt_pi.2 fun j => ?_
  have hcj : Continuous fun s => h s j := (continuous_apply j).comp hhe
  exact (hcj.integral_hasStrictDerivAt a t).hasDerivAt.const_add (x₀ j)

theorem lip {n : ℕ} (M : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {C : ℝ} (hC : ‖M‖ ≤ C) :
    LipschitzOnWith C.toNNReal (fun x => M x) univ := by
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ ((norm_nonneg _).trans hC)]
  exact (M.le_opNorm _).trans (by gcongr)

theorem uniq {n : ℕ} {a b : ℝ} {M : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hM : ContinuousOn M (Ioo a b)) {f g : ℝ → Fin n → ℂ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (M t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (M t (g t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (h : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  intro t ht
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min ht.1 ht₀.1)
  obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt ht.2 ht₀.2)
  rw [lt_min_iff] at hc2
  rw [max_lt_iff] at hd1
  have hsub : Icc c d ⊆ Ioo a b := fun s hs => ⟨hc1.trans_le hs.1, hs.2.trans_lt hd2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono hsub)
  have hs2 : ∀ s ∈ Ioo c d, s ∈ Ioo a b := fun s hs => hsub (Ioo_subset_Icc_self hs)
  exact ODE_solution_unique_of_mem_Ioo (v := fun t x => M t x) (s := fun _ => univ) (K := C.toNNReal)
    (fun s hs => lip _ (hC s (Ioo_subset_Icc_self hs)))
    (⟨hc2.2, hd1.2⟩ : t₀ ∈ Ioo c d)
    (fun s hs => ⟨hf s (hs2 s hs), mem_univ _⟩) (fun s hs => ⟨hg s (hs2 s hs), mem_univ _⟩) h
    ⟨hc2.1, hd1.1⟩

theorem extend1 {n : ℕ} {a b δ ε : ℝ} {M : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hM : ContinuousOn M (Ioo 0 ε)) (ha : 0 < a) (haδ : a < δ)
    (hab : a < b) (hb : b < ε) {x : ℝ → Fin n → ℂ}
    (hx : ∀ t ∈ Ioo 0 δ, HasDerivAt x (M t (x t)) t) :
    ∃ w : ℝ → Fin n → ℂ, (∀ t ∈ Ioo 0 b, HasDerivAt w (M t (w t)) t) ∧ ∀ t ≤ a, w t = x t := by
  have hsub : Icc a b ⊆ Ioo 0 ε := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  obtain ⟨y, hy0, hy⟩ := forward hab.le M (hM.mono hsub) (x a)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono hsub)
  have hag : ∀ t, a ≤ t → t < min δ b → x t = y t := by
    intro t hat ht
    rw [lt_min_iff] at ht
    have hx' : ∀ s ∈ Icc a t, HasDerivAt x (M s (x s)) s :=
      fun s hs => hx s ⟨ha.trans_le hs.1, hs.2.trans_lt ht.1⟩
    have hy' : ∀ s ∈ Icc a t, HasDerivAt y (M s (y s)) s :=
      fun s hs => hy s ⟨hs.1, hs.2.trans ht.2.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => M t x) (s := fun _ => univ)
      (K := C.toNNReal)
      (fun s hs => lip _ (hC s ⟨hs.1, hs.2.le.trans ht.2.le⟩))
      (fun s hs => (hx' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hx' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun s hs => (hy' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hy' s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      hy0.symm ⟨hat, le_rfl⟩
  refine ⟨fun t => if t ≤ a then x t else y t, fun t ht => ?_, fun t ht => by simp [ht]⟩
  by_cases h : t < min δ b
  · have he : (fun t => if t ≤ a then x t else y t) =ᶠ[𝓝 t] x := by
      filter_upwards [gt_mem_nhds h] with s hs
      split_ifs with h1
      · rfl
      · exact (hag s (not_le.1 h1).le hs).symm
    have := (hx t ⟨ht.1, h.trans_le (min_le_left _ _)⟩).congr_of_eventuallyEq he
    rwa [← he.eq_of_nhds] at this
  · have h1 : a < t := (lt_min haδ hab).trans_le (not_lt.1 h)
    have he : (fun t => if t ≤ a then x t else y t) =ᶠ[𝓝 t] y := by
      filter_upwards [lt_mem_nhds h1] with s hs
      simp [not_le.2 hs]
    have := (hy t ⟨h1.le, ht.2.le⟩).congr_of_eventuallyEq he
    rwa [← he.eq_of_nhds] at this

theorem extend {n : ℕ} {a δ ε : ℝ} {M : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hM : ContinuousOn M (Ioo 0 ε)) (ha : 0 < a) (haδ : a < δ) (haε : a < ε)
    {x : ℝ → Fin n → ℂ} (hx : ∀ t ∈ Ioo 0 δ, HasDerivAt x (M t (x t)) t) :
    ∃ w : ℝ → Fin n → ℂ, (∀ t ∈ Ioo 0 ε, HasDerivAt w (M t (w t)) t) ∧
      ∀ t ∈ Ioo 0 a, w t = x t := by
  have h1 : ∀ b, ∃ w : ℝ → Fin n → ℂ, b ∈ Ioo a ε →
      (∀ t ∈ Ioo 0 b, HasDerivAt w (M t (w t)) t) ∧ ∀ t ≤ a, w t = x t := by
    intro b
    by_cases hb : b ∈ Ioo a ε
    · obtain ⟨w, hw⟩ := extend1 hM ha haδ hb.1 hb.2 hx
      exact ⟨w, fun _ => hw⟩
    · exact ⟨x, fun h => absurd h hb⟩
  choose W hW using h1
  let β : ℝ → ℝ := fun t => (max t a + ε) / 2
  have hβ : ∀ t < ε, β t ∈ Ioo a ε ∧ t < β t := by
    intro t ht
    have h1 := le_max_left t a
    have h2 := le_max_right t a
    have h3 := max_lt ht haε
    simp only [β, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have key : ∀ b ∈ Ioo a ε, ∀ b' ∈ Ioo a ε, ∀ t, 0 < t → t < b → t < b' → W b t = W b' t := by
    intro b hb b' hb' t ht0 htb htb'
    refine uniq (a := 0) (b := min b b') (t₀ := a)
      (hM.mono (Ioo_subset_Ioo_right ((min_le_left _ _).trans hb.2.le)))
      (fun s hs => (hW b hb).1 s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (fun s hs => (hW b' hb').1 s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
      ⟨ha, lt_min hb.1 hb'.1⟩ ?_ ⟨ht0, lt_min htb htb'⟩
    rw [(hW b hb).2 a le_rfl, (hW b' hb').2 a le_rfl]
  refine ⟨fun t => W (β t) t, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hβ t ht.2
    have he : (fun t => W (β t) t) =ᶠ[𝓝 t] W (β t) := by
      filter_upwards [gt_mem_nhds h2, gt_mem_nhds ht.2, lt_mem_nhds ht.1] with s hs hs2 hs3
      obtain ⟨h3, h4⟩ := hβ s hs2
      exact key _ h3 _ h1 s hs3 h4 hs
    exact ((hW _ h1).1 t ⟨ht.1, h2⟩).congr_of_eventuallyEq he
  · exact (hW _ (hβ t (ht.2.trans haε)).1).2 t ht.2.le

/-- Independence and spanning from the asymptotic behaviour. -/
theorem basis_of_asymp {n : ℕ} {ε : ℝ} (hε : 0 < ε) {M : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hM : ContinuousOn M (Ioo 0 ε)) (lam : Fin n → ℝ) (v : Fin n → Fin n → ℂ)
    (hv : LinearIndependent ℂ v) (x : Fin n → ℝ → Fin n → ℂ)
    (hx : ∀ j, ∀ t ∈ Ioo 0 ε, HasDerivAt (x j) (M t (x j t)) t)
    (hl : ∀ j, Tendsto (fun t : ℝ => t ^ (-lam j) • x j t) (𝓝[>] 0) (𝓝 (v j)))
    (y : ℝ → Fin n → ℂ) (hy : ∀ t ∈ Ioo 0 ε, HasDerivAt y (M t (y t)) t) :
    ∃! c : Fin n → ℂ, ∀ t ∈ Ioo (0 : ℝ) ε, y t = ∑ j, c j • x j t := by
  have hcomb : ∀ c : Fin n → ℂ, ∀ t ∈ Ioo 0 ε,
      HasDerivAt (fun t => ∑ j, c j • x j t) (M t (∑ j, c j • x j t)) t := by
    intro c t ht
    have h1 : ∀ j ∈ Finset.univ, HasDerivAt (fun t => c j • x j t) (c j • M t (x j t)) t :=
      fun j _ => (hx j t ht).const_smul (c j)
    simp only [map_sum, map_smul]
    exact HasDerivAt.fun_sum h1
  have hmid : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  have hind : LinearIndependent ℂ (fun j => x j (ε / 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => c j ≠ 0) lam
      (by obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hi]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    have hz : EqOn (fun t => ∑ j, c j • x j t) (fun _ => 0) (Ioo 0 ε) :=
      uniq hM (hcomb c) (fun t _ => by simpa using hasDerivAt_const t (0 : Fin n → ℂ)) hmid hc
    have hlim : Tendsto (fun t : ℝ => ∑ j, c j • (t ^ (lam j - lam i) • (t ^ (-lam j) • x j t)))
        (𝓝[>] 0) (𝓝 (∑ j, c j • ((if lam j = lam i then (1:ℝ) else 0) • v j))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      by_cases hcj : c j = 0
      · simp [hcj]
      refine Tendsto.const_smul (Tendsto.smul ?_ (hl j)) _
      split_ifs with h
      · simp [h]
      · have hpos : 0 < lam j - lam i := sub_pos.2 (lt_of_le_of_ne (hmin j hcj) (Ne.symm h))
        have := (Real.continuousAt_rpow_const 0 (lam j - lam i) (Or.inr hpos.le)).tendsto
        rw [Real.zero_rpow hpos.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (fun t : ℝ => ∑ j, c j • (t ^ (lam j - lam i) • (t ^ (-lam j) • x j t)))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      have h1 := hz ht
      simp only at h1
      have h2 : ∀ j, c j • (t ^ (lam j - lam i) • (t ^ (-lam j) • x j t))
          = t ^ (-lam i) • (c j • x j t) := by
        intro j
        rw [smul_smul, ← Real.rpow_add ht.1, smul_comm]
        congr 2
        ring
      simp_rw [h2]
      rw [← Finset.smul_sum, h1, smul_zero]
    have h0 := tendsto_nhds_unique hlim hlim0
    have h3 := (Fintype.linearIndependent_iff.1 hv)
      (fun j => c j * ((if lam j = lam i then (1:ℝ) else 0 : ℝ) : ℂ)) (by
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul, Complex.coe_smul]) i
    simp [hi] at h3
  let b := Module.Basis.mk hind (hind.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb : ∀ j, b j = x j (ε / 2) := fun j => by simp [b]
  refine ⟨fun j => b.repr (y (ε / 2)) j, ?_, ?_⟩
  · refine uniq hM hy (hcomb _) hmid ?_
    have := b.sum_repr (y (ε / 2))
    simp only [hb] at this
    exact this.symm
  · intro c hc
    have h1 := hc _ hmid
    ext j
    have h2 : y (ε / 2) = ∑ j, c j • b j := by simp only [hb]; exact h1
    simp only [h2]
    rw [b.repr_sum_self]

theorem split_lt {a b t : ℝ} (ht : t ∈ Icc a b) (h : ℝ → ℂ) :
    ∫ s in a..b, (if s < t then h s else 0) = ∫ s in a..t, h s := by
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2), intervalIntegral.integral_of_le ht.1,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
  filter_upwards [this] with s hs
  simp only [indicator, mem_Ioc]
  have := ht.2
  rcases lt_or_gt_of_ne hs with h1 | h1
  · have : s ≤ b := by linarith
    simp [h1, h1.le, this]
  · simp [not_lt.2 h1.le, not_le.2 h1]

theorem split_gt {a b t : ℝ} (ht : t ∈ Icc a b) (h : ℝ → ℂ) :
    ∫ s in a..b, (if t < s then h s else 0) = ∫ s in t..b, h s := by
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2), intervalIntegral.integral_of_le ht.2,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext s
  simp only [indicator, mem_Ioc]
  by_cases h1 : t < s
  · simp [h1, ht.1.trans_lt h1]
  · simp [h1]

/-- A solution near the singular point with a prescribed limit. -/
theorem singular {n : ℕ} {r : ℝ} (hr : 0 < r) {B : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hB : ContinuousOn B (Ico 0 r)) (μ : Fin n → ℝ) (g : Fin n → ℂ) (hg : ∀ j, (μ j : ℂ) * g j = 0) :
    ∃ δ ∈ Ioo 0 r, ∃ z : ℝ → Fin n → ℂ, Tendsto z (𝓝[>] 0) (𝓝 g) ∧
      ∀ t ∈ Ioo 0 δ, HasDerivAt z (fun j => (μ j : ℂ) / (t : ℂ) * z t j + B t (z t) j) t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.mono (Icc_subset_Ico_right (by linarith : r / 2 < r)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by linarith⟩)
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (r / 2) (1 / (2 * C + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδr : δ ≤ r / 2 := hδdef ▸ min_le_left _ _
  have hδC : C * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * C + 1) := hδdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hBδ : ContinuousOn B (Icc 0 δ) := hB.mono (Icc_subset_Ico_right (by linarith))
  let K : Fin n → ℝ → ℝ → ℝ := fun j t s =>
    if μ j ≤ 0 then (if s < t then (s / t) ^ (-μ j) else 0) else (if t < s then -(t / s) ^ (μ j) else 0)
  have hK1 : ∀ j, ∀ t ∈ Icc 0 δ, ∀ s ∈ Icc 0 δ, |K j t s| ≤ 1 := by
    intro j t ht s hs
    simp only [K]
    split_ifs with h1 h2 h2
    · have : 0 ≤ s / t := div_nonneg hs.1 ht.1
      rw [abs_of_nonneg (Real.rpow_nonneg this _)]
      exact Real.rpow_le_one this (div_le_one_of_le₀ h2.le ht.1) (by linarith)
    · simp
    · have : 0 ≤ t / s := div_nonneg ht.1 hs.1
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg this _)]
      exact Real.rpow_le_one this (div_le_one_of_le₀ h2.le hs.1) (by linarith)
    · simp
  obtain ⟨z, hz, hz2⟩ := fix hδ0.le K B hBδ C hC0 (fun s hs => hC s ⟨hs.1, hs.2.trans hδr⟩)
    (by
      intro j t
      by_cases h : μ j ≤ 0
      · simp only [K, h, if_true]
        exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
      · simp only [K, h, if_false]
        exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)
    hK1
    (by
      intro j t ht
      have h1 : ‖∫ s in (0:ℝ)..δ, |K j t s|‖ ≤ 1 * |δ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [uIoc_of_le hδ0.le] at hs
        simpa using hK1 j t ht s (Ioc_subset_Icc_self hs)
      rw [sub_zero, abs_of_pos hδ0, one_mul] at h1
      have h2 := (Real.le_norm_self _).trans h1
      nlinarith)
    (by
      intro j t₀ ht₀ s hs hst
      refine ContinuousAt.continuousWithinAt ?_
      by_cases h : μ j ≤ 0
      · simp only [K, h, if_true]
        rcases lt_or_gt_of_ne hst with h1 | h1
        · have ht0 : t₀ ≠ 0 := (hs.1.trans h1).ne'
          have : ContinuousAt (fun t => (s / t) ^ (-μ j)) t₀ :=
            (continuousAt_const.div continuousAt_id ht0).rpow_const (Or.inr (by linarith))
          refine this.congr ?_
          filter_upwards [lt_mem_nhds h1] with t ht
          simp [ht]
        · refine (continuousAt_const (y := (0:ℝ))).congr ?_
          filter_upwards [gt_mem_nhds h1] with t ht
          simp [not_lt.2 (le_of_lt ht)]
      · simp only [K, h, if_false]
        rcases lt_or_gt_of_ne hst with h1 | h1
        · refine (continuousAt_const (y := (0:ℝ))).congr ?_
          filter_upwards [lt_mem_nhds h1] with t ht
          simp [not_lt.2 (le_of_lt ht)]
        · have : ContinuousAt (fun t => -(t / s) ^ (μ j)) t₀ :=
            ((continuousAt_id.div_const s).rpow_const (Or.inr (by linarith))).neg
          refine this.congr ?_
          filter_upwards [gt_mem_nhds h1] with t ht
          simp [ht])
    (fun _ => g) continuousOn_const
  have hz0 : z 0 = g := by
    ext j
    rw [hz2 0 ⟨le_rfl, hδ0.le⟩ j]
    have : ∫ s in (0:ℝ)..δ, (K j 0 s : ℂ) * B s (z s) j = ∫ s in (0:ℝ)..δ, (0:ℂ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le hδ0.le] at hs
      have : K j 0 s = 0 := by
        simp only [K]
        split_ifs with h1 h2 h2
        · exact absurd hs.1 (not_lt.2 h2.le)
        · rfl
        · rw [zero_div, Real.zero_rpow (by linarith), neg_zero]
        · rfl
      simp [this]
    rw [this]
    simp
  refine ⟨δ, ⟨hδ0, by linarith⟩, z, ?_, fun t ht => hasDerivAt_pi.2 fun j => ?_⟩
  · have h1 := (hz 0 ⟨le_rfl, hδ0.le⟩).tendsto
    rw [hz0] at h1
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hδ0]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hh : ContinuousOn (fun s => B s (z s) j) (Icc 0 δ) :=
    (continuous_apply j).comp_continuousOn (hBδ.clm_apply hz)
  let p : ℝ → ℂ := fun s => ((s ^ (-μ j) : ℝ) : ℂ) * B s (z s) j
  have hp : ContinuousOn p (Ioc 0 δ) := by
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) (hh.mono Ioc_subset_Icc_self)
    exact continuousOn_id.rpow_const fun s hs => Or.inl hs.1.ne'
  have hpt : ContinuousAt p t := hp.continuousAt (Ioc_mem_nhds ht.1 ht.2)
  have hpm : StronglyMeasurableAtFilter p (𝓝 t) volume :=
    (hp.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hF : ∃ F : ℝ → ℂ, HasDerivAt F (p t) t ∧
      ∀ u ∈ Ioo 0 δ, z u j = g j + ((u ^ μ j : ℝ) : ℂ) * F u := by
    by_cases h : μ j ≤ 0
    · have hp' : ContinuousOn p (Icc 0 δ) := by
        refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) hh
        exact continuousOn_id.rpow_const fun s hs => Or.inr (by linarith)
      refine ⟨fun u => ∫ s in (0:ℝ)..u, p s, ?_, fun u hu => ?_⟩
      · refine intervalIntegral.integral_hasDerivAt_right ?_ hpm hpt
        refine (hp'.mono ?_).intervalIntegrable
        rw [uIcc_of_le ht.1.le]
        exact Icc_subset_Icc_right ht.2.le
      · rw [hz2 u ⟨hu.1.le, hu.2.le⟩ j]
        congr 1
        rw [← intervalIntegral.integral_const_mul,
          ← split_lt (⟨hu.1.le, hu.2.le⟩ : u ∈ Icc 0 δ)]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hδ0.le] at hs
        simp only [K, h, if_true, p]
        split_ifs with h2
        · rw [Real.div_rpow hs.1 hu.1.le, Real.rpow_neg hu.1.le, div_inv_eq_mul]
          push_cast
          ring
        · simp
    · refine ⟨fun u => -∫ s in u..δ, p s, ?_, fun u hu => ?_⟩
      · have := (intervalIntegral.integral_hasDerivAt_left (b := δ) (f := p) ?_ hpm hpt).neg
        · rw [neg_neg] at this
          exact this
        refine (hp.mono ?_).intervalIntegrable
        rw [uIcc_of_le ht.2.le]
        exact fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩
      · rw [hz2 u ⟨hu.1.le, hu.2.le⟩ j]
        congr 1
        rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul,
          ← split_gt (⟨hu.1.le, hu.2.le⟩ : u ∈ Icc 0 δ)]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hδ0.le] at hs
        simp only [K, h, if_false, p]
        split_ifs with h2
        · rw [Real.div_rpow hu.1.le hs.1, Real.rpow_neg hs.1]
          push_cast
          ring
        · simp
  obtain ⟨F, hF1, hF2⟩ := hF
  have hpow : HasDerivAt (fun u : ℝ => ((u ^ μ j : ℝ) : ℂ)) ((μ j * t ^ (μ j - 1) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).ofReal_comp
  have hd := (hpow.mul hF1).const_add (g j)
  have he : (fun u => z u j) =ᶠ[𝓝 t] fun u => g j + ((u ^ μ j : ℝ) : ℂ) * F u := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using hF2 u hu
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  rw [hF2 t ht]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have e1 : ((t ^ μ j : ℝ) : ℂ) * ((t ^ (-μ j) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1]; simp
  have e2 : ((μ j * t ^ (μ j - 1) : ℝ) : ℂ) = (μ j : ℂ) / t * ((t ^ μ j : ℝ) : ℂ) := by
    rw [Real.rpow_sub_one ht.1.ne']; push_cast; ring
  simp only [p]
  rw [e2, ← mul_assoc, e1, one_mul, mul_add, div_mul_eq_mul_div _ _ (g j), hg j]
  ring

open OMA.S_mo_344237_c2 in
theorem final : type_of% @OMA.S_mo_344237_c2.main := by
  intro n ε hε A S _ _ hS lam v _ hv
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    (LinearMap.toContinuousLinearMap (E := Fin n → ℂ) (F' := Fin n → ℂ) (𝕜 := ℂ)).toLinearMap ∘ₗ
      (Matrix.toLin' (R := ℂ) (m := Fin n) (n := Fin n)).toLinearMap
  have hLa : ∀ X w, L X w = X.mulVec w := fun X w => by simp [L]
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hSc : ContinuousOn S (Ioo (-ε) ε) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hS i j).continuousOn
  have hNc : ContinuousOn (fun t => L (Complex.I • S t)) (Ioo (-ε) ε) :=
    hLc.comp_continuousOn (hSc.const_smul Complex.I)
  let M : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fun t => L ((Complex.I / (t : ℂ)) • A) + L (Complex.I • S t)
  have hM : ContinuousOn M (Ioo 0 ε) := by
    refine ContinuousOn.add (hLc.comp_continuousOn ?_)
      (hNc.mono (Ioo_subset_Ioo_left (by linarith)))
    refine ContinuousOn.smul (f := fun t : ℝ => Complex.I / (t : ℂ)) ?_ continuousOn_const
    refine continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t ht => ?_
    exact_mod_cast ht.1.ne'
  have hsol : ∀ y : ℝ → Fin n → ℂ,
      IsSolution A S ε y ↔ ∀ t ∈ Ioo 0 ε, HasDerivAt y (M t (y t)) t := by
    intro y
    simp only [IsSolution, M, add_apply, hLa]
  let P : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := v.equivFun.toContinuousLinearEquiv
  have hPs : ∀ w, P.symm w = ∑ j, w j • v j := fun w => v.equivFun_symm_apply w
  have hA : ∀ w, (Complex.I • A).mulVec (P.symm w) = P.symm (fun j => (lam j : ℂ) * w j) := by
    intro w
    rw [hPs, hPs, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hv, smul_smul, mul_comm]
  have hex : ∀ i, ∃ x : ℝ → Fin n → ℂ, (∀ t ∈ Ioo 0 ε, HasDerivAt x (M t (x t)) t) ∧
      Tendsto (fun t : ℝ => t ^ (-lam i) • x t) (𝓝[>] 0) (𝓝 (v i)) := by
    intro i
    let B : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fun t =>
      (P : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).comp
        ((L (Complex.I • S t)).comp (P.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))
    have hB : ContinuousOn B (Ico 0 ε) :=
      continuousOn_const.clm_comp
        ((hNc.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩).clm_comp continuousOn_const)
    obtain ⟨δ, hδ, z, hz1, hz2⟩ := singular hε hB (fun j => lam j - lam i) (Pi.single i 1) (by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h])
    have hloc : ∀ t ∈ Ioo 0 δ, HasDerivAt (fun t : ℝ => t ^ lam i • P.symm (z t))
        (M t (t ^ lam i • P.symm (z t))) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => t ^ lam i) (lam i * t ^ (lam i - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
      have h2 : HasDerivAt (fun t : ℝ => P.symm (z t)) (P.symm (fun j =>
          ((lam j - lam i : ℝ) : ℂ) / (t : ℂ) * z t j + B t (z t) j)) t :=
        ((P.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz2 t ht)
      refine (h1.smul h2).congr_deriv ?_
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have e1 : (fun j => ((lam j - lam i : ℝ) : ℂ) / (t : ℂ) * z t j + B t (z t) j)
          = (1 / (t : ℂ)) • (fun j => (lam j : ℂ) * z t j) - ((lam i : ℂ) / t) • z t
            + P (L (Complex.I • S t) (P.symm (z t))) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, B]
        push_cast
        simp only [Function.comp_apply]
        ring
      rw [e1, map_add, map_sub, map_smul, map_smul, ← hA, P.symm_apply_apply]
      have e2 : M t (t ^ lam i • P.symm (z t)) = ((t ^ lam i : ℝ) : ℂ) •
          ((1 / (t : ℂ)) • (Complex.I • A).mulVec (P.symm (z t))
            + L (Complex.I • S t) (P.symm (z t))) := by
        rw [← Complex.coe_smul, map_smul]
        congr 1
        simp only [M, add_apply, hLa, Matrix.smul_mulVec, smul_smul]
        congr 2
        ring
      rw [e2, ← Complex.coe_smul, ← Complex.coe_smul (lam i * t ^ (lam i - 1)),
        Real.rpow_sub_one ht.1.ne']
      push_cast
      module
    obtain ⟨x, hx1, hx2⟩ := extend hM (half_pos hδ.1) (half_lt_self hδ.1)
      ((half_lt_self hδ.1).trans hδ.2) hloc
    refine ⟨x, hx1, ?_⟩
    have hlim : Tendsto (fun t => P.symm (z t)) (𝓝[>] 0) (𝓝 (v i)) := by
      have := (P.symm.continuous.tendsto (Pi.single i 1)).comp hz1
      have e : P.symm (Pi.single i 1) = v i := by
        rw [hPs, Finset.sum_eq_single i] <;> simp +contextual
      rwa [e] at this
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ.1)] with t ht
    rw [hx2 t ht, smul_smul, ← Real.rpow_add ht.1]
    simp
  choose x hx1 hx2 using hex
  refine ⟨x, fun j => (hsol _).2 (hx1 j), fun y hy => ?_, hx2⟩
  exact basis_of_asymp hε hM lam v v.linearIndependent x hx1 hx2 y ((hsol y).1 hy)

end OMA.P_mo_344237_c2

theorem OMA.solution : type_of% @OMA.S_mo_344237_c2.main :=
  OMA.P_mo_344237_c2.final
