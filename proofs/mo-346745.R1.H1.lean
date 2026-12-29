import OMAReductions.R_mo_346745_R1

-- Step mo-346745.R1.H1: hypothesis H1 of reduction mo-346745.R1
-- Credit: @ordinarybob

open Filter MeasureTheory OMA.S_mo_346745
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

theorem OMA.solution : OMA.R_mo_346745_R1.H1 := by
  intro n f
  let g : Lp ℂ 2 (volume : Measure (Space n)) := 𝓕 f
  let B (m : ℕ) : Set (Space n) := Metric.closedBall (0 : Space n) (m : ℝ)
  have hBm (m : ℕ) : MeasurableSet (B m) := Metric.isClosed_closedBall.measurableSet
  have hg_mem (m : ℕ) : MemLp ((B m).indicator g) 2 (volume : Measure (Space n)) :=
    (Lp.memLp g).indicator (hBm m)
  let gm (m : ℕ) : Lp ℂ 2 (volume : Measure (Space n)) := (hg_mem m).toLp ((B m).indicator g)
  let F (m : ℕ) : Lp ℂ 2 (volume : Measure (Space n)) := 𝓕⁻ (gm m)
  refine ⟨F, ?_, ?_⟩
  · have hgm_tendsto : Tendsto gm atTop (𝓝 g) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      let g0 : Space n → ℂ := (Lp.aestronglyMeasurable g).mk g
      have hg0_meas : Measurable g0 := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
      have hg0_ae : (g : Space n → ℂ) =ᵐ[volume] g0 := (Lp.aestronglyMeasurable g).ae_eq_mk
      have hg0_mem : MemLp g0 2 (volume : Measure (Space n)) := (Lp.memLp g).ae_eq hg0_ae
      have heq_norm (m : ℕ) : eLpNorm (⇑(gm m) - ⇑g) 2 (volume : Measure (Space n)) =
          (∫⁻ x, ‖(B m).indicator g0 x - g0 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
        have hae : (⇑(gm m) - ⇑g) =ᵐ[volume] fun x => (B m).indicator g0 x - g0 x := by
          filter_upwards [MemLp.coeFn_toLp (hg_mem m), hg0_ae] with x hx1 hx2
          by_cases hx : x ∈ B m <;> simp [gm, hx1, hx2, hx]
        rw [eLpNorm_congr_ae hae,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp
      have hlint : Tendsto (fun m => ∫⁻ x, ‖(B m).indicator g0 x - g0 x‖ₑ ^ (2 : ℝ) ∂volume)
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun m => ∫⁻ x, ‖(B m).indicator g0 x - g0 x‖ₑ ^ (2 : ℝ) ∂volume)
            atTop (𝓝 (∫⁻ _ : Space n, (0 : ℝ≥0∞) ∂volume)) := by
          refine tendsto_lintegral_of_dominated_convergence
            (fun x => ‖g0 x‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
          · intro m
            exact (((hg0_meas.indicator (hBm m)).sub hg0_meas).enorm).pow_const _
          · intro m
            refine Eventually.of_forall fun x => ?_
            by_cases hx : x ∈ B m
            · simp [hx]
            · simp [hx]
          · have hlt := hg0_mem.eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
            simp only [ENNReal.toReal_ofNat, one_div] at hlt
            intro htop
            rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
            exact lt_irrefl ⊤ hlt
          · refine Eventually.of_forall fun x => ?_
            refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun m hm => ?_
            have hx : x ∈ B m := by
              simp only [B, Metric.mem_closedBall, dist_zero_right]
              exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hm)
            simp [hx]
        simpa using hdom
      have hrpow : Tendsto
          (fun m => (∫⁻ x, ‖(B m).indicator g0 x - g0 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)))
          atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / (2 : ℝ)))) :=
        (ENNReal.continuous_rpow_const.tendsto 0).comp hlint
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
      simpa only [heq_norm] using hrpow
    have hF : Tendsto (fun m => 𝓕⁻ (gm m)) atTop (𝓝 (𝓕⁻ g)) :=
      ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm.continuous.tendsto g).comp hgm_tendsto
    simpa only [F, g, FourierPair.fourierInv_fourier_eq] using hF
  · intro m
    let h : Space n → ℂ := (B m).indicator g
    have hh_int : Integrable h (volume : Measure (Space n)) := by
      have hfin : volume (B m) < ⊤ := (isCompact_closedBall (0 : Space n) (m : ℝ)).measure_lt_top
      have : IsFiniteMeasure (volume.restrict (B m)) := ⟨by simpa using hfin⟩
      have hmem_res : MemLp (g : Space n → ℂ) 2 (volume.restrict (B m)) :=
        (Lp.memLp g).restrict (B m)
      have hint_on : IntegrableOn (g : Space n → ℂ) (B m) volume :=
        hmem_res.integrable (by norm_num)
      exact (integrable_indicator_iff (hBm m)).mpr hint_on
    have hpi_eq (y : Space n) : partialInverse f m y = 𝓕⁻ h y := by
      unfold partialInverse
      rw [Real.fourierInv_eq', ← integral_indicator (hBm m)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B m
      · simp [h, g, hx, smul_eq_mul, mul_comm]
      · simp [h, hx]
    have hcont : Continuous (partialInverse f m) := by
      have heq : partialInverse f m =
          VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ (Space n)) h := by
        ext y
        rw [hpi_eq y, Real.fourierInv_eq]
        simp [VectorFourier.fourierIntegral]
      rw [heq]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner.neg hh_int
    have hloc : LocallyIntegrable (fun y => F m y - partialInverse f m y) volume :=
      ((Lp.memLp (F m)).locallyIntegrable (by norm_num)).sub hcont.locallyIntegrable
    have hzero : (fun y => F m y - partialInverse f m y) =ᵐ[volume] 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      intro φ hφ_smooth hφ_cpt
      have hψ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
      have hψ2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ φ) :=
        (Complex.ofRealCLM.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).comp hφ_smooth
      let ψ : SchwartzMap (Space n) ℂ := hψ1.toSchwartzMap hψ2
      have hF_eq : ∫ y, ψ y • F m y = ∫ y, ψ y • partialInverse f m y := by
        have h1 : ∫ y, ψ y • F m y = Lp.toTemperedDistribution (F m) ψ :=
          (Lp.toTemperedDistribution_apply (F m) ψ).symm
        have h2 : Lp.toTemperedDistribution (F m) ψ =
            Lp.toTemperedDistribution (gm m) (𝓕⁻ ψ) := by
          change (Lp.toTemperedDistribution (𝓕⁻ (gm m))) ψ = _
          rw [← Lp.fourierInv_toTemperedDistribution_eq (gm m)]
          rfl
        have h3 : Lp.toTemperedDistribution (gm m) (𝓕⁻ ψ) =
            ∫ x, (𝓕⁻ ψ) x * h x := by
          rw [Lp.toTemperedDistribution_apply]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (hg_mem m)] with x hx
          exact congrArg ((𝓕⁻ ψ) x * ·) hx
        have h4 : ∫ x, (𝓕⁻ ψ) x * h x = ∫ y, ψ y * 𝓕⁻ h y := by
          have hfub := VectorFourier.integral_bilin_fourierIntegral_eq_flip
            (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ (Space n))
            Real.continuous_fourierChar continuous_inner.neg hh_int
            (ψ.integrable (μ := (volume : Measure (Space n))))
          have hflip : (-innerₗ (Space n)).flip = -innerₗ (Space n) := by
            ext x y
            simp [real_inner_comm]
          rw [hflip] at hfub
          have hL : ∀ y, VectorFourier.fourierIntegral Real.fourierChar volume
              (-innerₗ (Space n)) h y = 𝓕⁻ h y := fun y => by
            rw [Real.fourierInv_eq]; simp [VectorFourier.fourierIntegral]
          have hR : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume
              (-innerₗ (Space n)) (ψ : Space n → ℂ) x = (𝓕⁻ ψ) x := fun x => by
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
            simp [VectorFourier.fourierIntegral]
          simp only [ContinuousLinearMap.mul_apply', hL, hR] at hfub
          calc ∫ x, (𝓕⁻ ψ) x * h x
              = ∫ x, h x * (𝓕⁻ ψ) x := by simp_rw [mul_comm]
            _ = ∫ y, 𝓕⁻ h y * ψ y := hfub.symm
            _ = ∫ y, ψ y * 𝓕⁻ h y := by simp_rw [mul_comm]
        rw [h1, h2, h3, h4]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [hpi_eq y, smul_eq_mul]
      have hint1 : Integrable (fun y => ψ y • F m y) volume := by
        have hψL2 : MemLp (ψ : Space n → ℂ) 2 volume := ψ.memLp 2 volume
        change Integrable (⇑ψ * ⇑(F m)) volume
        exact hψL2.integrable_mul (Lp.memLp (F m))
      have hint2 : Integrable (fun y => ψ y • partialInverse f m y) volume := by
        have hbd : ∀ y, ‖partialInverse f m y‖ ≤ ∫ x, ‖h x‖ := by
          intro y
          rw [hpi_eq y, Real.fourierInv_eq']
          calc ‖∫ x, Complex.exp (↑(2 * Real.pi * ⟪x, y⟫) * Complex.I) • h x‖
              ≤ ∫ x, ‖Complex.exp (↑(2 * Real.pi * ⟪x, y⟫) * Complex.I) • h x‖ :=
                norm_integral_le_integral_norm _
            _ = ∫ x, ‖h x‖ := by
                refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                dsimp only
                rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (ψ.integrable.norm.mul_const (∫ x, ‖h x‖)).mono'
          ((ψ.continuous.aestronglyMeasurable).smul hcont.aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hbd y) (norm_nonneg _)
      have hsub : ∫ y, ψ y • (F m y - partialInverse f m y) = 0 := by
        simp_rw [smul_sub]
        rw [integral_sub hint1 hint2, hF_eq, sub_self]
      simpa [ψ, Complex.real_smul] using hsub
    filter_upwards [hzero] with y hy
    exact sub_eq_zero.mp hy
