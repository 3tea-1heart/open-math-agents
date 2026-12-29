import OMAReductions.R_finance_skewed_cauchy_diversification_order_R1

-- Step finance-skewed-cauchy-diversification-order.R1.H2: hypothesis H2 of reduction finance-skewed-cauchy-diversification-order.R1
-- Credit: @vika527

section Proof

open MeasureTheory Filter Topology Real Set
open scoped ENNReal FourierTransform
open OMA.S_finance_skewed_cauchy_diversification_order

private noncomputable def gfun (β x : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)

private noncomputable def ffun (β y : ℝ) : ℝ :=
  (2 / Real.pi) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y * t) *
      Real.cos ((2 * β / Real.pi) * t * Real.log t)

private lemma integrableOn_exp_neg_zero : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
    (fun t _ => by simp) measurableSet_Ioi

private lemma integral_exp_neg_zero : (∫ t : ℝ in Ioi 0, Real.exp (-t)) = 1 :=
  integral_exp_neg_Ioi_zero

private lemma g_integrand_aesm (β x : ℝ) :
    AEStronglyMeasurable (fun t : ℝ =>
      Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t))
      (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  exact (by fun_prop : ContinuousAt (fun u => Real.exp (-u) *
    Real.cos (x * u + (2 * β / Real.pi) * u * Real.log u)) t).continuousWithinAt

private lemma g_integrand_integrable (β x : ℝ) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)) (Ioi 0) := by
  refine integrableOn_exp_neg_zero.mono' (g_integrand_aesm β x) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma f_eq_g_add_neg (β y : ℝ) : ffun β y = gfun β y + gfun β (-y) := by
  unfold ffun gfun
  rw [← mul_add, ← integral_add (g_integrand_integrable β y) (g_integrand_integrable β (-y))]
  have heq : (fun t : ℝ =>
      Real.exp (-t) * Real.cos (y * t + (2 * β / Real.pi) * t * Real.log t) +
      Real.exp (-t) * Real.cos (-y * t + (2 * β / Real.pi) * t * Real.log t)) =
      fun t : ℝ => 2 * (Real.exp (-t) * Real.cos (y * t) *
        Real.cos ((2 * β / Real.pi) * t * Real.log t)) := by
    ext t
    rw [neg_mul, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  rw [heq, integral_const_mul]
  ring

private lemma g_continuous (β : ℝ) : Continuous (gfun β) := by
  unfold gfun
  apply Continuous.const_mul
  apply continuous_of_dominated (bound := fun t : ℝ => Real.exp (-t))
  · exact g_integrand_aesm β
  · intro x
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · exact integrableOn_exp_neg_zero
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    fun_prop

private lemma f_continuous (β : ℝ) : Continuous (ffun β) := by
  have h : ffun β = fun y => gfun β y + gfun β (-y) := funext (f_eq_g_add_neg β)
  rw [h]
  exact (g_continuous β).add ((g_continuous β).comp continuous_neg)

private lemma g_abs_le (β x : ℝ) : |gfun β x| ≤ 1 / Real.pi := by
  unfold gfun
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  apply mul_le_of_le_one_right (by positivity)
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · exact integrableOn_exp_neg_zero
        · filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    _ = 1 := integral_exp_neg_zero

private lemma f_abs_le (β y : ℝ) : |ffun β y| ≤ 2 / Real.pi := by
  rw [f_eq_g_add_neg]
  calc |gfun β y + gfun β (-y)| ≤ |gfun β y| + |gfun β (-y)| := abs_add_le _ _
    _ ≤ 1 / Real.pi + 1 / Real.pi := add_le_add (g_abs_le β y) (g_abs_le β (-y))
    _ = 2 / Real.pi := by ring

private lemma norm_stableChar (β t : ℝ) : ‖stableChar β t‖ = Real.exp (-|t|) := by
  unfold stableChar
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma tendsto_abs_mul_log_zero :
    Tendsto (fun u : ℝ => |u| * Real.log |u|) (𝓝 0) (𝓝 0) := by
  have hbound : ∀ᶠ u in 𝓝 (0 : ℝ), ‖|u| * Real.log |u|‖ ≤ 2 * Real.sqrt |u| := by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
      simpa [Real.dist_eq] using hu
    filter_upwards [hev] with u hu
    rw [Real.norm_eq_abs]
    by_cases hu0 : u = 0
    · subst u; simp
    · set v := |u|
      have hvpos : 0 < v := abs_pos.mpr hu0
      have hvlt : v < 1 := hu
      have hlog_neg : Real.log v ≤ 0 := Real.log_nonpos hvpos.le hvlt.le
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hvpos.le hlog_neg)]
      have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvpos
      have hlog_inv : Real.log (Real.sqrt v)⁻¹ ≤ (Real.sqrt v)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
      have hlog_eq : -Real.log v = 2 * Real.log (Real.sqrt v)⁻¹ := by
        rw [Real.log_inv, Real.log_sqrt hvpos.le]
        ring
      have hmul : v * (Real.sqrt v)⁻¹ = Real.sqrt v := by
        calc v * (Real.sqrt v)⁻¹ = (Real.sqrt v * Real.sqrt v) * (Real.sqrt v)⁻¹ := by
              rw [Real.mul_self_sqrt hvpos.le]
          _ = Real.sqrt v := by field_simp [hsqrt_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlog_inv hvpos.le]
  have hlim : Tendsto (fun u : ℝ => 2 * Real.sqrt |u|) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ => 2 * Real.sqrt |u|) := by fun_prop
    simpa using hcont.tendsto 0
  exact squeeze_zero_norm' hbound hlim

private lemma stableChar_continuous (β : ℝ) : Continuous (stableChar β) := by
  unfold stableChar
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt]
    have hlim : Tendsto (fun u : ℝ => -((|u| : ℝ) : ℂ) *
        (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => |u|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      have h2 := tendsto_abs_mul_log_zero
      have hre : Tendsto (fun u : ℝ =>
          (-((|u| : ℝ) : ℂ) * (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|)).re)
          (𝓝 0) (𝓝 0) := by
        have : (fun u : ℝ =>
            (-((|u| : ℝ) : ℂ) * (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|)).re) =
            fun u : ℝ => -|u| := by
          ext u; simp [Complex.mul_re, Complex.mul_im]
        rw [this]
        simpa using h1.neg
      have him : Tendsto (fun u : ℝ =>
          (-((|u| : ℝ) : ℂ) * (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|)).im)
          (𝓝 0) (𝓝 0) := by
        have : (fun u : ℝ =>
            (-((|u| : ℝ) : ℂ) * (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|)).im) =
            fun u : ℝ => -(β * (2 / Real.pi)) * Real.sign u * (|u| * Real.log |u|) := by
          ext u; simp [Complex.mul_re, Complex.mul_im]; ring
        rw [this]
        refine squeeze_zero_norm (a := fun u : ℝ => |β * (2 / Real.pi)| * |(|u| * Real.log |u|)|) ?_ ?_
        · intro u
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
          have hs : |Real.sign u| ≤ 1 := by
            rcases lt_trichotomy u 0 with hneg | rfl | hpos
            · simp [Real.sign_of_neg hneg]
            · simp
            · simp [Real.sign_of_pos hpos]
          calc |β * (2 / Real.pi)| * |Real.sign u| * |(|u| * Real.log |u|)|
              ≤ |β * (2 / Real.pi)| * 1 * |(|u| * Real.log |u|)| := by gcongr
            _ = |β * (2 / Real.pi)| * |(|u| * Real.log |u|)| := by ring
        · simpa using h2.abs.const_mul |β * (2 / Real.pi)|
      have hcomb := ((Complex.continuous_ofReal.tendsto 0).comp hre).add
        (((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I)
      have hcomb0 : Tendsto (fun u : ℝ =>
          (-|u| : ℝ) + (-(|u| * (β * (2 / Real.pi) * Real.sign u * Real.log |u|)) : ℝ) * Complex.I)
          (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using hcomb
      refine hcomb0.congr fun u => ?_
      rw [Real.log_abs]; push_cast; ring
    have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hlim
    simpa [Function.comp_def] using hexp
  · rcases (lt_or_gt_of_ne ht).symm with hpos | hneg
    · have hev : (fun u : ℝ => Complex.exp (-((|u| : ℝ) : ℂ) *
          (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|))) =ᶠ[𝓝 t]
          fun u : ℝ => Complex.exp (-(u : ℂ) *
            (1 + Complex.I * β * (2 / Real.pi) * 1 * Real.log u)) := by
        filter_upwards [Ioi_mem_nhds hpos] with u hu
        have hu' : 0 < u := hu
        simp [abs_of_pos hu', Real.sign_of_pos hu']
      refine ContinuousAt.congr ?_ hev.symm
      have hlog : ContinuousAt (fun u : ℝ => Real.log u) t := Real.continuousAt_log ht
      fun_prop
    · have hev : (fun u : ℝ => Complex.exp (-((|u| : ℝ) : ℂ) *
          (1 + Complex.I * β * (2 / Real.pi) * Real.sign u * Real.log |u|))) =ᶠ[𝓝 t]
          fun u : ℝ => Complex.exp (-((-u : ℝ) : ℂ) *
            (1 + Complex.I * β * (2 / Real.pi) * (-1) * Real.log (-u))) := by
        filter_upwards [Iio_mem_nhds hneg] with u hu
        have hu' : u < 0 := hu
        simp [abs_of_neg hu', Real.sign_of_neg hu']
      refine ContinuousAt.congr ?_ hev.symm
      have hlog : ContinuousAt (fun u : ℝ => Real.log (-u)) t :=
        (Real.continuousAt_log (by linarith)).comp continuous_neg.continuousAt
      fun_prop

private lemma integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
    integrableOn_exp_neg_zero.congr_fun (fun t (ht : 0 < t) => by simp [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iic 0) (f := fun t : ℝ => Real.exp (-|t|))
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext t; simp
    rw [hpre] at hcomp
    refine hcomp.mp ?_
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact h1.congr_fun (fun t _ => by simp) measurableSet_Ioi
  exact integrableOn_univ.mp (by
    rw [← Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1)

private lemma setIntegral_Iic_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E) : (∫ t in Iic (0 : ℝ), H t) = ∫ t in Ioi (0 : ℝ), H (-t) := by
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding H (Iic 0)
  have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext t; simp
  rw [hpre] at hmp
  rw [← hmp, MeasureTheory.integral_Ici_eq_integral_Ioi]

private lemma integral_split_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → E} (hHint : Integrable H volume) :
    (∫ t : ℝ, H t) = (∫ t in Ioi (0 : ℝ), H t) + ∫ t in Iic (0 : ℝ), H t := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hHint.integrableOn hHint.integrableOn, add_comm]

private lemma integral_stableChar_eq_g (β x : ℝ) :
    (∫ ξ : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) *
      stableChar β (2 * Real.pi * ξ)) = (gfun β x : ℂ) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set H : ℝ → ℂ := fun t => Complex.exp (-(Complex.I * x * t)) * stableChar β t
  have hsub : (∫ ξ : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) *
      stableChar β (2 * Real.pi * ξ)) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, H t := by
    have h := Measure.integral_comp_mul_left H (2 * Real.pi)
    simp only [abs_of_pos (inv_pos.mpr hpi), Complex.real_smul, Complex.ofReal_inv] at h
    convert h using 2
    ext ξ; dsimp [H]; congr 2; push_cast; ring
  rw [hsub]
  have hHint : Integrable H volume :=
    integrable_exp_neg_abs.mono'
      (((by fun_prop : Continuous fun t : ℝ => Complex.exp (-(Complex.I * x * t))).mul
        (stableChar_continuous β)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [norm_mul, show -(Complex.I * (x : ℂ) * (t : ℂ)) = ((-(x * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_stableChar])
  rw [integral_split_zero hHint, setIntegral_Iic_eq_Ioi_neg H,
    ← integral_add hHint.integrableOn hHint.comp_neg.integrableOn]
  have hpoint : EqOn (fun t : ℝ => H t + H (-t))
      (fun t : ℝ => ((2 * (Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)) : ℝ) : ℂ))
      (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    set θ : ℝ := x * t + (2 * β / Real.pi) * t * Real.log t
    have h1 : H t = (Real.exp (-t) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      simp only [H, stableChar, abs_of_pos ht, Real.sign_of_pos ht, ← Complex.exp_add,
        Complex.ofReal_exp, Complex.ofReal_neg, θ]
      congr 1; push_cast; ring
    have h2 : H (-t) = (Real.exp (-t) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [H, stableChar, abs_neg, abs_of_pos ht, Real.sign_of_neg (neg_lt_zero.mpr ht),
        ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, θ]
      congr 1; push_cast; ring
    rw [h1, h2, ← mul_add]
    have hcos : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      ring
    rw [hcos]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    show (∫ t in Ioi (0 : ℝ),
        ((2 * (Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)) : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ),
        2 * (Real.exp (-t) * Real.cos (x * t + (2 * β / Real.pi) * t * Real.log t)) : ℝ) : ℂ) from
      integral_ofReal]
  unfold gfun
  rw [integral_const_mul]
  push_cast
  have hpine : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpine]

private lemma integral_schwartz_eq {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) (φ : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, φ x ∂μ) = ∫ x : ℝ, φ x * (gfun β x : ℂ) := by
  have hinv : ∀ x : ℝ, φ x = ∫ ξ : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * x * ξ) * (𝓕 (φ : ℝ → ℂ) ξ) := by
    intro x
    have h := φ.continuous.fourierInv_fourier_eq φ.integrable
      (SchwartzMap.fourierTransformCLM ℂ φ).integrable
    have hval := congrFun h x
    rw [Real.fourierInv_eq'] at hval
    rw [← hval]
    congr 1; ext ξ
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  calc (∫ x : ℝ, φ x ∂μ)
      = ∫ x : ℝ, (∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) *
          (𝓕 (φ : ℝ → ℂ) ξ)) ∂μ := by
        congr 1; ext x; exact hinv x
    _ = ∫ ξ : ℝ, (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ξ) *
          (𝓕 (φ : ℝ → ℂ) ξ) ∂μ) := by
        apply integral_integral_swap
        have hFint : Integrable (𝓕 (φ : ℝ → ℂ)) volume :=
          (SchwartzMap.fourierTransformCLM ℂ φ).integrable
        have hbd : Integrable (fun p : ℝ × ℝ => ‖𝓕 (φ : ℝ → ℂ) p.2‖) (μ.prod volume) :=
          ((integrable_const (1 : ℝ)).mul_prod hFint.norm).congr
            (Eventually.of_forall fun p => by simp)
        refine hbd.mono' ?_ (Eventually.of_forall fun p => by
          change ‖Complex.exp (2 * Real.pi * Complex.I * p.1 * p.2) * 𝓕 (φ : ℝ → ℂ) p.2‖ ≤ _
          rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * p.1 * p.2 =
              ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
        exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * p.1 * p.2)).mul
          ((SchwartzMap.fourierTransformCLM ℂ φ).continuous.comp continuous_snd)).aestronglyMeasurable
    _ = ∫ ξ : ℝ, (𝓕 (φ : ℝ → ℂ) ξ) * stableChar β (2 * Real.pi * ξ) := by
        congr 1; ext ξ
        rw [integral_mul_const, mul_comm]
        congr 1
        rw [← hchar (2 * Real.pi * ξ), charFun_apply_real]
        congr 1; ext x
        congr 1; push_cast; ring
    _ = ∫ ξ : ℝ, (∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) * φ x) *
          stableChar β (2 * Real.pi * ξ) := by
        congr 1; ext ξ
        congr 1
        rw [Real.fourier_eq']
        congr 1; ext x
        simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
        congr 2; push_cast; ring
    _ = ∫ ξ : ℝ, ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) * φ x *
          stableChar β (2 * Real.pi * ξ) := by
        congr 1; ext ξ; exact (integral_mul_const _ _).symm
    _ = ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) * φ x *
          stableChar β (2 * Real.pi * ξ) := by
        apply integral_integral_swap
        have hs : Integrable (fun ξ : ℝ => Real.exp (-|2 * Real.pi * ξ|)) volume :=
          integrable_exp_neg_abs.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
        have hbd : Integrable (fun p : ℝ × ℝ => Real.exp (-|2 * Real.pi * p.1|) * ‖φ p.2‖)
            (volume.prod volume) := hs.mul_prod φ.integrable.norm
        refine hbd.mono' ?_ (Eventually.of_forall fun p => by
          change ‖Complex.exp (-(2 * Real.pi * Complex.I * p.2 * p.1)) * φ p.2 *
            stableChar β (2 * Real.pi * p.1)‖ ≤ _
          rw [norm_mul, norm_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * p.2 * p.1) =
              ((-(2 * Real.pi * p.2 * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, norm_stableChar, mul_comm])
        exact ((((by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (-(2 * Real.pi * Complex.I * p.2 * p.1))).mul
            (φ.continuous.comp continuous_snd)).mul
            ((stableChar_continuous β).comp (continuous_const.mul continuous_fst)))).aestronglyMeasurable
    _ = ∫ x : ℝ, φ x * (gfun β x : ℂ) := by
        congr 1; ext x
        have heq : (fun ξ : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) * φ x *
            stableChar β (2 * Real.pi * ξ)) =
            fun ξ : ℝ => φ x * (Complex.exp (-(2 * Real.pi * Complex.I * x * ξ)) *
              stableChar β (2 * Real.pi * ξ)) := by ext ξ; ring
        rw [heq, integral_const_mul, integral_stableChar_eq_g]

private lemma integral_compact_smooth_eq {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t)
    {φ : ℝ → ℝ} (hcpt : HasCompactSupport φ) (hsm : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ x : ℝ, φ x ∂μ) = ∫ x : ℝ, φ x * gfun β x := by
  let ψ : SchwartzMap ℝ ℂ := (hcpt.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hsm)
  have h := integral_schwartz_eq hchar ψ
  have h2 : (∫ x : ℝ, ψ x ∂μ) = ((∫ x : ℝ, φ x ∂μ : ℝ) : ℂ) := integral_ofReal
  have h3 : (∫ x : ℝ, ψ x * (gfun β x : ℂ)) = ((∫ x : ℝ, φ x * gfun β x : ℝ) : ℂ) := by
    have : (fun x : ℝ => ψ x * (gfun β x : ℂ)) = fun x : ℝ => ((φ x * gfun β x : ℝ) : ℂ) := by
      ext x
      have hψ : ψ x = (φ x : ℂ) := rfl
      rw [hψ, Complex.ofReal_mul]
    rw [this]
    exact integral_ofReal
  rw [h2, h3] at h
  exact Complex.ofReal_injective h

private lemma g_nonneg {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) (x₀ : ℝ) : 0 ≤ gfun β x₀ := by
  by_contra! hneg
  have hopen : IsOpen {x : ℝ | gfun β x < 0} := isOpen_lt (g_continuous β) continuous_const
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hopen x₀ hneg
  let b : ContDiffBump x₀ := ⟨R / 2, R, by linarith, by linarith⟩
  have heq := integral_compact_smooth_eq hchar b.hasCompactSupport b.contDiff
  have hnonneg : 0 ≤ ∫ x : ℝ, b x ∂μ := integral_nonneg fun x => b.nonneg
  have hstrict : (∫ x : ℝ, b x * gfun β x) < 0 := by
    have hint : Integrable (fun x : ℝ => b x * gfun β x) volume :=
      (b.continuous.mul (g_continuous β)).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
    have hnonpos : ∀ x, b x * gfun β x ≤ 0 := fun x => by
      by_cases hx : x ∈ Metric.ball x₀ R
      · exact mul_nonpos_of_nonneg_of_nonpos b.nonneg (le_of_lt (hRsub hx))
      · have : b x = 0 := b.zero_of_le_dist (by simpa [Metric.mem_ball] using hx)
        simp [this]
    have hneg_pos : 0 < ∫ x : ℝ, -(b x * gfun β x) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => neg_nonneg.mpr (hnonpos x)) hint.neg]
      have hsub : Metric.ball x₀ (R / 2) ⊆ Function.support (fun x => -(b x * gfun β x)) := by
        intro x hx
        have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        have hgx : gfun β x < 0 := hRsub (Metric.ball_subset_ball (by linarith) hx)
        simp [hbx, ne_of_lt hgx]
      exact lt_of_lt_of_le (by simp [Real.volume_ball]; linarith) (measure_mono hsub)
    rw [integral_neg] at hneg_pos
    linarith
  linarith

private lemma mu_eq_withDensity {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (gfun β x)) := by
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gfun β x))
  apply Measure.ext_of_Ioc μ ν
  intro a b hab
  set c := (a + b) / 2
  set L := (b - a) / 2
  have hL : 0 < L := by dsimp [L]; linarith
  have hgbnd : ∀ x, |gfun β x| ≤ 1 / Real.pi := g_abs_le β
  have hgpos : ∀ x, 0 ≤ gfun β x := g_nonneg hchar
  let ε : ℕ → ℝ := fun n => L / (n + 2 : ℝ)
  have hεpos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hεlt : ∀ n, ε n < L := fun n => div_lt_self hL (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [ε, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp this).const_mul L
  let φin : ℕ → ContDiffBump c := fun n =>
    ⟨L - ε n, L, by linarith [hεlt n], by linarith [hεpos n]⟩
  have hφin_lim : ∀ x : ℝ, Tendsto (fun n => φin n x) atTop (𝓝 ((Ioo a b).indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · simp only [indicator_of_mem hx]
      have hd : |x - c| < L := by
        rw [abs_lt]; dsimp [c, L]; constructor <;> linarith [hx.1, hx.2]
      have hev : ∀ᶠ n in atTop, φin n x = 1 := by
        filter_upwards [hεlim.eventually (gt_mem_nhds (by linarith : 0 < L - |x - c|))] with n hn
        exact (φin n).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq]; dsimp [φin]; linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · simp only [indicator_of_notMem hx]
      have hd : L ≤ |x - c| := by
        by_contra! hlt
        rw [abs_lt] at hlt
        exact hx ⟨by dsimp [c, L] at hlt; linarith, by dsimp [c, L] at hlt; linarith⟩
      exact tendsto_const_nhds.congr fun n =>
        ((φin n).zero_of_le_dist (by rw [Real.dist_eq]; exact hd)).symm
  have hμ_in : (∫ x, (Ioo a b).indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∫ x, (Ioo a b).indicator (fun _ => (1 : ℝ)) x * gfun β x := by
    have hL1 : Tendsto (fun n => ∫ x, φin n x ∂μ) atTop
        (𝓝 (∫ x, (Ioo a b).indicator (fun _ => (1 : ℝ)) x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φin n).continuous.aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (φin n).nonneg]; exact (φin n).le_one)
        (Eventually.of_forall hφin_lim)
    have hR1 : Tendsto (fun n => ∫ x, φin n x * gfun β x) atTop
        (𝓝 (∫ x, (Ioo a b).indicator (fun _ => (1 : ℝ)) x * gfun β x)) :=
      tendsto_integral_of_dominated_convergence
        ((Ioo a b).indicator (fun _ => 1 / Real.pi))
        (fun n => ((φin n).continuous.mul (g_continuous β)).aestronglyMeasurable)
        ((integrableOn_const (by simp [Real.volume_Ioo] : volume (Ioo a b) ≠ ⊤)).integrable_indicator
          measurableSet_Ioo)
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ioo a b
          · simp only [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φin n).nonneg]
            exact (mul_le_of_le_one_left (abs_nonneg _) (φin n).le_one).trans (hgbnd x)
          · have hd : L ≤ |x - c| := by
              by_contra! hlt; rw [abs_lt] at hlt
              exact hx ⟨by dsimp [c, L] at hlt; linarith, by dsimp [c, L] at hlt; linarith⟩
            have hz : φin n x = 0 := (φin n).zero_of_le_dist (by rw [Real.dist_eq]; exact hd)
            simp [hx, hz])
        (Eventually.of_forall fun x => (hφin_lim x).mul_const (gfun β x))
    exact tendsto_nhds_unique
      (hL1.congr fun n => integral_compact_smooth_eq hchar (φin n).hasCompactSupport (φin n).contDiff) hR1
  let φout : ℕ → ContDiffBump c := fun n =>
    ⟨L, L + ε n, hL, by linarith [hεpos n]⟩
  have hφout_lim : ∀ x : ℝ, Tendsto (fun n => φout n x) atTop (𝓝 ((Icc a b).indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx]
      have hd : |x - c| ≤ L := by
        rw [abs_le]; dsimp [c, L]; constructor <;> linarith [hx.1, hx.2]
      exact tendsto_const_nhds.congr fun n =>
        ((φout n).one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hd)).symm
    · simp only [indicator_of_notMem hx]
      have hd : L < |x - c| := by
        by_contra! hle; rw [abs_le] at hle
        exact hx ⟨by dsimp [c, L] at hle; linarith, by dsimp [c, L] at hle; linarith⟩
      have hev : ∀ᶠ n in atTop, φout n x = 0 := by
        filter_upwards [hεlim.eventually (gt_mem_nhds (by linarith : 0 < |x - c| - L))] with n hn
        exact (φout n).zero_of_le_dist (by rw [Real.dist_eq]; dsimp [φout]; linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hμ_out : (∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x ∂μ) =
      ∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x * gfun β x := by
    have hL2 : Tendsto (fun n => ∫ x, φout n x ∂μ) atTop
        (𝓝 (∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (φout n).continuous.aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (φout n).nonneg]; exact (φout n).le_one)
        (Eventually.of_forall hφout_lim)
    have hR2 : Tendsto (fun n => ∫ x, φout n x * gfun β x) atTop
        (𝓝 (∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x * gfun β x)) :=
      tendsto_integral_of_dominated_convergence
        ((Icc (a - L) (b + L)).indicator (fun _ => 1 / Real.pi))
        (fun n => ((φout n).continuous.mul (g_continuous β)).aestronglyMeasurable)
        ((integrableOn_const (by simp [Real.volume_Icc] : volume (Icc (a - L) (b + L)) ≠ ⊤)).integrable_indicator
          measurableSet_Icc)
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Icc (a - L) (b + L)
          · simp only [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φout n).nonneg]
            exact (mul_le_of_le_one_left (abs_nonneg _) (φout n).le_one).trans (hgbnd x)
          · have hd : L + ε n ≤ |x - c| := by
              have h2L : 2 * L ≤ |x - c| := by
                by_contra! hlt; rw [abs_lt] at hlt
                exact hx ⟨by dsimp [c, L] at hlt ⊢; linarith, by dsimp [c, L] at hlt ⊢; linarith⟩
              linarith [hεlt n]
            have hz : φout n x = 0 := (φout n).zero_of_le_dist (by rw [Real.dist_eq]; exact hd)
            simp [hx, hz])
        (Eventually.of_forall fun x => (hφout_lim x).mul_const (gfun β x))
    exact tendsto_nhds_unique
      (hL2.congr fun n => integral_compact_smooth_eq hchar (φout n).hasCompactSupport (φout n).contDiff) hR2
  have hreal_oo : μ.real (Ioo a b) = ∫ x in Ioo a b, gfun β x := by
    rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_one] at hμ_in
    rw [hμ_in, ← integral_indicator measurableSet_Ioo]
    congr 1; ext x; by_cases hx : x ∈ Ioo a b <;> simp [hx]
  have hreal_cc : μ.real (Icc a b) = ∫ x in Icc a b, gfun β x := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one] at hμ_out
    rw [hμ_out, ← integral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]
  have hIoo_eq_Ioc : (∫ x in Ioo a b, gfun β x) = ∫ x in Ioc a b, gfun β x :=
    setIntegral_congr_set Ioo_ae_eq_Ioc
  have hIcc_eq_Ioc : (∫ x in Icc a b, gfun β x) = ∫ x in Ioc a b, gfun β x :=
    setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hreal_oc : μ.real (Ioc a b) = ∫ x in Ioc a b, gfun β x := by
    apply le_antisymm
    · calc μ.real (Ioc a b) ≤ μ.real (Icc a b) := measureReal_mono Ioc_subset_Icc_self
        _ = ∫ x in Ioc a b, gfun β x := by rw [hreal_cc, hIcc_eq_Ioc]
    · calc ∫ x in Ioc a b, gfun β x = μ.real (Ioo a b) := by rw [hreal_oo, hIoo_eq_Ioc]
        _ ≤ μ.real (Ioc a b) := measureReal_mono Ioo_subset_Ioc_self
  have hgint : IntegrableOn (gfun β) (Ioc a b) :=
    (g_continuous β).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [show μ (Ioc a b) = ENNReal.ofReal (μ.real (Ioc a b)) from
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm,
    hreal_oc,
    ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hgpos),
    withDensity_apply _ measurableSet_Ioc]

private lemma f_nonneg {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) (y : ℝ) : 0 ≤ ffun β y := by
  rw [f_eq_g_add_neg]
  exact add_nonneg (g_nonneg hchar y) (g_nonneg hchar (-y))

private lemma g_integrable {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) : Integrable (gfun β) volume := by
  have hmu := mu_eq_withDensity hchar
  have hfin : (∫⁻ x, ENNReal.ofReal (gfun β x)) < ⊤ := by
    have : (volume.withDensity (fun x => ENNReal.ofReal (gfun β x))) univ = μ univ := by
      rw [← hmu]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this]; exact measure_lt_top μ univ
  have hgpos := g_nonneg hchar
  refine ⟨(g_continuous β).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (hgpos _)] using hfin

private lemma f_integrableOn_Ioi {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) : IntegrableOn (ffun β) (Ioi 0) := by
  have hg := g_integrable hchar
  have hgn : IntegrableOn (fun y => gfun β (-y)) (Ioi 0) := hg.comp_neg.integrableOn
  exact (hg.integrableOn.add hgn).congr_fun (fun y _ => (f_eq_g_add_neg β y).symm) measurableSet_Ioi

private lemma integral_f_Ioi_eq_one {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) : (∫ y in Ioi (0 : ℝ), ffun β y) = 1 := by
  have hmu := mu_eq_withDensity hchar
  have hg := g_integrable hchar
  have hgpos := g_nonneg hchar
  have hg1 : (∫ x : ℝ, gfun β x) = 1 := by
    have h1 : (∫⁻ x, ENNReal.ofReal (gfun β x)) = 1 := by
      have : (volume.withDensity (fun x => ENNReal.ofReal (gfun β x))) univ = μ univ := by
        rw [← hmu]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at this
      exact this
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hgpos)] at h1
    have h := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg hgpos), ENNReal.toReal_one] at h
    exact h
  have hsplit := integral_split_zero hg
  have hneg := setIntegral_Iic_eq_Ioi_neg (gfun β)
  have hgn : IntegrableOn (fun y => gfun β (-y)) (Ioi 0) := hg.comp_neg.integrableOn
  calc (∫ y in Ioi (0 : ℝ), ffun β y)
      = ∫ y in Ioi (0 : ℝ), (gfun β y + gfun β (-y)) := by
        congr 1; ext y; exact f_eq_g_add_neg β y
    _ = (∫ y in Ioi (0 : ℝ), gfun β y) + ∫ y in Ioi (0 : ℝ), gfun β (-y) :=
        integral_add hg.integrableOn hgn
    _ = (∫ y in Ioi (0 : ℝ), gfun β y) + ∫ y in Iic (0 : ℝ), gfun β y := by rw [hneg]
    _ = 1 := by rw [← hsplit, hg1]

private lemma abs_lintegral_eq_f {β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x : ℝ, h |x| ∂μ) = ∫⁻ y in Ioi (0 : ℝ), h y * ENNReal.ofReal (ffun β y) := by
  have hmu := mu_eq_withDensity hchar
  have hg_meas : Measurable (fun x => ENNReal.ofReal (gfun β x)) :=
    (g_continuous β).measurable.ennreal_ofReal
  change (∫⁻ x : ℝ, (h ∘ abs) x ∂μ) = _
  rw [hmu, lintegral_withDensity_eq_lintegral_mul _ hg_meas (hh.comp continuous_abs.measurable)]
  have hsplit : (∫⁻ x : ℝ, ENNReal.ofReal (gfun β x) * h |x|) =
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gfun β x) * h |x|) +
      (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (gfun β x) * h |x|) := by
    rw [← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl),
      Iic_union_Ioi, Measure.restrict_univ, add_comm]
  change (∫⁻ x : ℝ, ENNReal.ofReal (gfun β x) * h |x|) = _
  rw [hsplit]
  have h1 : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gfun β x) * h |x|) =
      ∫⁻ x in Ioi (0 : ℝ), h x * ENNReal.ofReal (gfun β x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by rw [abs_of_pos hx, mul_comm]
  have h2 : (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (gfun β x) * h |x|) =
      ∫⁻ x in Ioi (0 : ℝ), h x * ENNReal.ofReal (gfun β (-x)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x => ENNReal.ofReal (gfun β x) * h |x|) (Iic 0)
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext t; simp
    rw [hpre] at hmp
    rw [← hmp, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by
      rw [abs_neg, abs_of_pos hx, mul_comm]
  have hhm : Measurable (fun x => h x * ENNReal.ofReal (gfun β x)) := hh.mul hg_meas
  rw [h1, h2, ← lintegral_add_left hhm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun x _ => by
    rw [← mul_add, ← ENNReal.ofReal_add (g_nonneg hchar x) (g_nonneg hchar (-x)), ← f_eq_g_add_neg]

private lemma cdf_pair_formula {β s p : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) (hs : 0 < s) (hp0 : 0 < p) (hp1 : p < 1) :
    (μ.prod μ).real {x : ℝ × ℝ | p * |x.1| + (1 - p) * |x.2| ≤ s} =
      ∫ x in (0 : ℝ)..(s / p), ffun β x * ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y := by
  let S : Set (ℝ × ℝ) := {x | p * |x.1| + (1 - p) * |x.2| ≤ s}
  have hS : MeasurableSet S := isClosed_le (by fun_prop) continuous_const |>.measurableSet
  have h1mp : 0 < 1 - p := by linarith
  have hf_nn := f_nonneg hchar
  have hf_cont := f_continuous β
  have hmeas_inner : ∀ x : ℝ, (∫⁻ y : ℝ, S.indicator 1 (x, y) ∂μ) =
      if p * |x| ≤ s then
        ENNReal.ofReal (∫ y in (0 : ℝ)..((s - p * |x|) / (1 - p)), ffun β y)
      else 0 := by
    intro x
    let hx : ℝ → ℝ≥0∞ := fun t => if p * |x| + (1 - p) * t ≤ s then 1 else 0
    have hxm : Measurable hx := Measurable.ite (isClosed_le (by fun_prop) continuous_const).measurableSet
      measurable_const measurable_const
    have hind : (fun y => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) = fun y => hx |y| := by
      ext y; by_cases h : p * |x| + (1 - p) * |y| ≤ s <;> simp [S, hx, h]
    rw [hind, abs_lintegral_eq_f hchar hxm]
    by_cases hpx : p * |x| ≤ s
    · rw [if_pos hpx]
      set u := (s - p * |x|) / (1 - p)
      have hu : 0 ≤ u := div_nonneg (by linarith) h1mp.le
      have heq_set : (∫⁻ y in Ioi (0 : ℝ), hx y * ENNReal.ofReal (ffun β y)) =
          ∫⁻ y in Ioc (0 : ℝ) u, ENNReal.ofReal (ffun β y) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext y
        by_cases hy0 : 0 < y
        · have hiff : p * |x| + (1 - p) * y ≤ s ↔ y ≤ u := by
            rw [le_div_iff₀ h1mp]; constructor <;> intro h <;> linarith
          by_cases hyu : y ≤ u <;> simp [hx, hy0, hyu, hiff]
        · simp [hy0]
      rw [heq_set, intervalIntegral.integral_of_le hu,
        ofReal_integral_eq_lintegral_ofReal
          (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall hf_nn)]
    · rw [if_neg hpx]
      have hz : ∀ y ∈ Ioi (0 : ℝ), hx y * ENNReal.ofReal (ffun β y) = 0 := by
        intro y (hy : 0 < y)
        have hnot : ¬ (p * |x| + (1 - p) * y ≤ s) := by nlinarith
        simp [hx, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi hz, lintegral_zero]
  have hprod : (μ.prod μ) S =
      ∫⁻ x in Ioc (0 : ℝ) (s / p),
        ENNReal.ofReal (ffun β x * ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y) := by
    rw [Measure.prod_apply hS]
    have hpre : ∀ x : ℝ, μ (Prod.mk x ⁻¹' S) = ∫⁻ y : ℝ, S.indicator 1 (x, y) ∂μ := fun x => by
      rw [← lintegral_indicator_one (hS.preimage (measurable_prodMk_left))]
      congr 1
    simp_rw [hpre, hmeas_inner]
    let k : ℝ → ℝ≥0∞ := fun t =>
      if p * t ≤ s then ENNReal.ofReal (∫ y in (0 : ℝ)..((s - p * t) / (1 - p)), ffun β y) else 0
    have hkm : Measurable k := by
      refine Measurable.ite (isClosed_le (by fun_prop) continuous_const).measurableSet ?_ measurable_const
      refine Measurable.ennreal_ofReal ?_
      have hG : Continuous (fun u : ℝ => ∫ y in (0 : ℝ)..u, ffun β y) :=
        intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
      exact (hG.comp (by fun_prop)).measurable
    change (∫⁻ x : ℝ, k |x| ∂μ) = _
    rw [abs_lintegral_eq_f hchar hkm]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx0 : 0 < x
    · have hiff : p * x ≤ s ↔ x ≤ s / p := by rw [le_div_iff₀ hp0, mul_comm]
      by_cases hxp : x ≤ s / p
      · have hu : 0 ≤ (s - p * x) / (1 - p) := div_nonneg (by
          have := (le_div_iff₀ hp0).mp hxp; linarith) h1mp.le
        have hGn : 0 ≤ ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y := by
          rw [intervalIntegral.integral_of_le hu]
          exact setIntegral_nonneg measurableSet_Ioc fun y _ => hf_nn y
        simp [k, hx0, hxp, hiff.mpr hxp, ENNReal.ofReal_mul (hf_nn x), mul_comm]
      · simp [k, hx0, hxp, show ¬ p * x ≤ s from fun h => hxp (hiff.mp h)]
    · simp [hx0]
  have hcont_int : Continuous (fun x : ℝ =>
      ffun β x * ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y) := by
    have hG : Continuous (fun u : ℝ => ∫ y in (0 : ℝ)..u, ffun β y) :=
      intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    exact hf_cont.mul (hG.comp (by fun_prop))
  have hnn_int : ∀ x ∈ Ioc (0 : ℝ) (s / p),
      0 ≤ ffun β x * ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y := by
    intro x hx
    apply mul_nonneg (hf_nn x)
    have hu : 0 ≤ (s - p * x) / (1 - p) := div_nonneg (by
      have := (le_div_iff₀ hp0).mp hx.2; linarith) h1mp.le
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_nonneg measurableSet_Ioc fun y _ => hf_nn y
  have hint_x : IntegrableOn (fun x : ℝ =>
      ffun β x * ∫ y in (0 : ℝ)..((s - p * x) / (1 - p)), ffun β y) (Ioc 0 (s / p)) :=
    hcont_int.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hof := ofReal_integral_eq_lintegral_ofReal hint_x
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn_int)
  rw [Measure.real, hprod, ← hof, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc hnn_int),
    intervalIntegral.integral_of_le (div_nonneg hs.le hp0.le)]

private lemma cdf_pair_one {β s : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hchar : ∀ t, charFun μ t = stableChar β t) (hs : 0 < s) :
    (μ.prod μ).real {x : ℝ × ℝ | (1 : ℝ) * |x.1| + (1 - 1) * |x.2| ≤ s} =
      ∫ x in (0 : ℝ)..s, ffun β x := by
  have hf_nn := f_nonneg hchar
  have hf_cont := f_continuous β
  have hset : {x : ℝ × ℝ | (1 : ℝ) * |x.1| + (1 - 1) * |x.2| ≤ s} =
      {x : ℝ | |x| ≤ s} ×ˢ univ := by
    ext ⟨x, y⟩; simp
  rw [hset, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  let h : ℝ → ℝ≥0∞ := fun t => if t ≤ s then 1 else 0
  have hm : Measurable h := Measurable.ite (isClosed_le continuous_id continuous_const).measurableSet
    measurable_const measurable_const
  have hμs : μ {x : ℝ | |x| ≤ s} = ∫⁻ x in Ioc (0 : ℝ) s, ENNReal.ofReal (ffun β x) := by
    rw [show μ {x : ℝ | |x| ≤ s} = ∫⁻ x, h |x| ∂μ from by
      rw [← lintegral_indicator_one (isClosed_le continuous_abs continuous_const).measurableSet]
      congr 1]
    rw [abs_lintegral_eq_f hchar hm]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx0 : 0 < x
    · by_cases hxs : x ≤ s <;> simp [h, hx0, hxs]
    · simp [hx0]
  rw [hμs, ← ofReal_integral_eq_lintegral_ofReal
      (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall hf_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ => hf_nn x),
    intervalIntegral.integral_of_le hs.le]

end Proof

theorem OMA.solution : OMA.R_finance_skewed_cauchy_diversification_order_R1.H2 := by
  open MeasureTheory Filter Real Set in
  open scoped ENNReal Topology in
  intro β _ _ μ hμ hchar s hs
  let f := ffun β
  let A : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..s, (s - x) * f x * f (x + (s - x) / r) / r ^ 2
  let G : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..u, f y
  let F : ℝ → ℝ := fun p => (μ.prod μ).real {x | p * |x.1| + (1 - p) * |x.2| ≤ s}
  have hf_cont : Continuous f := f_continuous β
  have hf_nn : ∀ y, 0 ≤ f y := f_nonneg hchar
  have hf_bd : ∀ y, |f y| ≤ 2 / Real.pi := f_abs_le β
  have hf_int : IntegrableOn f (Ioi 0) := f_integrableOn_Ioi hchar
  have hf_tot : (∫ y in Ioi (0 : ℝ), f y) = 1 := integral_f_Ioi_eq_one hchar
  have hG_cont : Continuous G := intervalIntegral.continuous_primitive (fun a b =>
    hf_cont.intervalIntegrable a b) 0
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (f u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 u)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hf_cont.continuousAt
  have hG_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ G u := fun u hu => by
    change 0 ≤ ∫ y in (0 : ℝ)..u, f y
    rw [intervalIntegral.integral_of_le hu]
    exact setIntegral_nonneg measurableSet_Ioc fun y _ => hf_nn y
  have hG_le1 : ∀ u : ℝ, 0 ≤ u → G u ≤ 1 := fun u hu => by
    change (∫ y in (0 : ℝ)..u, f y) ≤ 1
    rw [intervalIntegral.integral_of_le hu, ← hf_tot]
    exact setIntegral_mono_set hf_int (Eventually.of_forall hf_nn)
      (Eventually.of_forall fun y hy => hy.1)
  have hG_tend : Tendsto G atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => ∫ y in Ioi (0 : ℝ), (Ioc 0 u).indicator f y) atTop
        (𝓝 (∫ y in Ioi (0 : ℝ), f y)) :=
      tendsto_integral_filter_of_dominated_convergence f
        (Eventually.of_forall fun u => hf_cont.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun u => Eventually.of_forall fun y => by
          by_cases hy : y ∈ Ioc 0 u <;> simp [hy, Real.norm_eq_abs, abs_of_nonneg (hf_nn y), hf_nn y])
        hf_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ici_mem_atTop y] with u (hu : y ≤ u)
          exact (indicator_of_mem (show y ∈ Ioc 0 u from ⟨hy, hu⟩) f).symm)
    rw [hf_tot] at h1
    refine h1.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
    dsimp only [G]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun x hx => hx.1),
      intervalIntegral.integral_of_le hu]
  refine ⟨f, A, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · -- Continuity of F on [1/2, 1] using dominated convergence on [0, 2*s].
    let K : ℝ → ℝ → ℝ := fun p x =>
      if p = 1 then (if x ≤ s then f x else 0)
      else if x < s / p then f x * G ((s - p * x) / (1 - p)) else 0
    have hFK : ∀ p ∈ Icc (1 / 2 : ℝ) 1, F p = ∫ x in Ioc (0 : ℝ) (2 * s), K p x := by
      intro p hp
      have hp0 : 0 < p := by linarith [hp.1]
      have hsp_le : s / p ≤ 2 * s := by rw [div_le_iff₀ hp0]; nlinarith [hp.1]
      by_cases hlt1 : p < 1
      · rw [show F p = ∫ x in (0 : ℝ)..(s / p), f x * G ((s - p * x) / (1 - p)) from
            cdf_pair_formula hchar hs hp0 hlt1,
          intervalIntegral.integral_of_le (div_nonneg hs.le hp0.le)]
        have heq_set : (∫ x in Ioc (0 : ℝ) (s / p), f x * G ((s - p * x) / (1 - p))) =
            ∫ x in Iio (s / p) ∩ Ioc (0 : ℝ) (2 * s), f x * G ((s - p * x) / (1 - p)) := by
          apply setIntegral_congr_set
          have : Iio (s / p) ∩ Ioc (0 : ℝ) (2 * s) = Ioo 0 (s / p) := by
            ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
            constructor
            · intro h; exact ⟨h.2.1, h.1⟩
            · intro h; exact ⟨h.2, h.1, by linarith⟩
          rw [this]; exact Ioo_ae_eq_Ioc.symm
        rw [heq_set, inter_comm, ← setIntegral_indicator measurableSet_Iio]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x _
        by_cases hx : x < s / p
        · simp [K, ne_of_lt hlt1, hx]
        · simp [K, ne_of_lt hlt1, hx]
      · have hp1 : p = 1 := le_antisymm hp.2 (not_lt.mp hlt1)
        subst hp1
        rw [show F 1 = ∫ x in (0 : ℝ)..s, f x from cdf_pair_one hchar hs,
          intervalIntegral.integral_of_le hs.le]
        have heq_set : (∫ x in Ioc (0 : ℝ) s, f x) =
            ∫ x in Iio s ∩ Ioc (0 : ℝ) (2 * s), f x := by
          apply setIntegral_congr_set
          have : Iio s ∩ Ioc (0 : ℝ) (2 * s) = Ioo 0 s := by
            ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
            constructor
            · intro h; exact ⟨h.2.1, h.1⟩
            · intro h; exact ⟨h.2, h.1, by linarith⟩
          rw [this]; exact Ioo_ae_eq_Ioc.symm
        rw [heq_set, inter_comm, ← setIntegral_indicator measurableSet_Iio]
        apply setIntegral_congr_ae measurableSet_Ioc
        have hne_s : ∀ᵐ x : ℝ, x ≠ s := by rw [ae_iff]; simp [measure_singleton]
        filter_upwards [hne_s] with x hxs _
        by_cases hx : x < s
        · simp [K, hx, hx.le]
        · simp [K, hx, show ¬ x ≤ s by linarith [lt_of_le_of_ne (not_lt.mp hx) hxs.symm]]
    intro p₀ hp₀
    have hp0_pos : 0 < p₀ := by linarith [hp₀.1]
    change Tendsto F (𝓝[Icc (1 / 2 : ℝ) 1] p₀) (𝓝 (F p₀))
    rw [hFK p₀ hp₀]
    refine (tendsto_integral_filter_of_dominated_convergence (F := K)
      (fun _ : ℝ => 2 / Real.pi) ?_ ?_ ?_ ?_).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_pos : 0 < p := by linarith [hp.1]
      by_cases h1 : p = 1
      · subst h1
        exact (hf_cont.aestronglyMeasurable.indicator (s := Iic s) measurableSet_Iic).congr
          (Eventually.of_forall fun x => by by_cases hx : x ≤ s <;> simp [K, hx])
      · have hcf : Continuous (fun x : ℝ => f x * G ((s - p * x) / (1 - p))) :=
          hf_cont.mul (hG_cont.comp (by fun_prop))
        exact (hcf.aestronglyMeasurable.indicator (s := Iio (s / p)) measurableSet_Iio).congr
          (Eventually.of_forall fun x => by by_cases hx : x < s / p <;> simp [K, h1, hx])
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_pos : 0 < p := by linarith [hp.1]
      filter_upwards with x
      dsimp only [K]
      by_cases hp1 : p = 1
      · rw [if_pos hp1]
        by_cases hx : x ≤ s
        · rw [if_pos hx, Real.norm_eq_abs]; exact hf_bd x
        · rw [if_neg hx, norm_zero]; positivity
      · rw [if_neg hp1]
        by_cases hx : x < s / p
        · rw [if_pos hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
          have h1mp : 0 < 1 - p := by linarith [lt_of_le_of_ne hp.2 hp1]
          have hu : 0 ≤ (s - p * x) / (1 - p) := div_nonneg (by
            have := (lt_div_iff₀ hp_pos).mp hx; linarith) h1mp.le
          rw [abs_of_nonneg (hG_nn _ hu)]
          exact (mul_le_of_le_one_right (hf_nn x) (hG_le1 _ hu)).trans
            (by rw [← abs_of_nonneg (hf_nn x)]; exact hf_bd x)
        · rw [if_neg hx, norm_zero]; positivity
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · have hne : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) (2 * s))), x ≠ s / p₀ := by
        rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with x hne_x
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · have hopen : ∀ᶠ p in 𝓝[Icc (1 / 2 : ℝ) 1] p₀, x < s / p := by
          have hc : ContinuousAt (fun p : ℝ => s / p) p₀ :=
            continuousAt_const.div continuousAt_id hp0_pos.ne'
          exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto |>.eventually (lt_mem_nhds hlt)
        by_cases hp0_eq : p₀ = 1
        · subst hp0_eq
          have hxs : x < s := by simpa using hlt
          have hK0 : K 1 x = f x := by simp [K, hxs.le]
          rw [hK0, Metric.tendsto_nhds]
          intro ε hε
          have hG1 : ∀ᶠ u in atTop, |G u - 1| < ε / (2 / Real.pi + 1) := by
            have := Metric.tendsto_nhds.mp hG_tend (ε / (2 / Real.pi + 1)) (by positivity)
            simpa [Real.dist_eq] using this
          obtain ⟨M, hM⟩ := eventually_atTop.mp hG1
          have hden_ev : ∀ᶠ p in 𝓝[Icc (1 / 2 : ℝ) 1] (1 : ℝ),
              s - x - (s - p * x) < (s - x) / 2 ∧
              1 - p < ((s - x) / 2) / (max M 1) := by
            have hc1 : ContinuousAt (fun p : ℝ => s - x - (s - p * x)) 1 := by fun_prop
            have hc2 : ContinuousAt (fun p : ℝ => 1 - p) 1 := by fun_prop
            have e1 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Icc (1 / 2 : ℝ) 1) hc1.tendsto).eventually
              (gt_mem_nhds (by linarith : s - x - (s - 1 * x) < (s - x) / 2))
            have hlt2 : 1 - 1 < ((s - x) / 2) / (max M 1) := by
              have : 0 < s - x := by linarith
              rw [sub_self]; positivity
            have e2 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Icc (1 / 2 : ℝ) 1) hc2.tendsto).eventually
              (gt_mem_nhds hlt2)
            filter_upwards [e1, e2] with p hp1 hp2
            exact ⟨hp1, hp2⟩
          filter_upwards [hopen, hden_ev, self_mem_nhdsWithin] with p hp_lt ⟨hp_num, hp_den⟩ hp_mem
          rw [Real.dist_eq]
          by_cases hpeq : p = 1
          · subst hpeq; simp [K, hxs.le, hε]
          · have h1mp : 0 < 1 - p := by linarith [lt_of_le_of_ne hp_mem.2 hpeq]
            have hKp : K p x = f x * G ((s - p * x) / (1 - p)) := by simp [K, hpeq, hp_lt]
            have harg_ge : M ≤ (s - p * x) / (1 - p) := by
              have hM_le : M ≤ max M 1 := le_max_left _ _
              have hm_pos : 0 < max M 1 := by positivity
              have h1 : max M 1 * (1 - p) < (s - x) / 2 := by
                have := (lt_div_iff₀ hm_pos).mp hp_den
                linarith
              have h2 : (s - x) / 2 < s - p * x := by linarith
              calc M ≤ max M 1 := hM_le
                _ ≤ (s - p * x) / (1 - p) := by
                  rw [le_div_iff₀ h1mp]; linarith
            rw [hKp, show f x * G ((s - p * x) / (1 - p)) - f x =
                f x * (G ((s - p * x) / (1 - p)) - 1) by ring, abs_mul, abs_of_nonneg (hf_nn x)]
            have hG_err := hM _ harg_ge
            have hfx_le : f x ≤ 2 / Real.pi := by
              rw [← abs_of_nonneg (hf_nn x)]; exact hf_bd x
            calc f x * |G ((s - p * x) / (1 - p)) - 1|
                ≤ (2 / Real.pi) * (ε / (2 / Real.pi + 1)) :=
                  mul_le_mul hfx_le hG_err.le (abs_nonneg _) (by positivity)
              _ < (2 / Real.pi + 1) * (ε / (2 / Real.pi + 1)) := by
                  apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)
        · have h1mp0 : 0 < 1 - p₀ := by linarith [lt_of_le_of_ne hp₀.2 hp0_eq]
          have hlim_arg : Tendsto (fun p : ℝ => (s - p * x) / (1 - p))
              (𝓝[Icc (1 / 2 : ℝ) 1] p₀) (𝓝 ((s - p₀ * x) / (1 - p₀))) := by
            have hc : ContinuousAt (fun p : ℝ => (s - p * x) / (1 - p)) p₀ :=
              (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
                (continuousAt_const.sub continuousAt_id) h1mp0.ne'
            exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
          have hne1 : ∀ᶠ p in 𝓝[Icc (1 / 2 : ℝ) 1] p₀, p ≠ 1 :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually
              (isOpen_ne.mem_nhds hp0_eq)
          have hK_eq : ∀ᶠ p in 𝓝[Icc (1 / 2 : ℝ) 1] p₀,
              K p x = f x * G ((s - p * x) / (1 - p)) := by
            filter_upwards [hopen, hne1] with p hp hne
            simp [K, hne, hp]
          have hK0 : K p₀ x = f x * G ((s - p₀ * x) / (1 - p₀)) := by simp [K, hp0_eq, hlt]
          rw [hK0]
          exact ((hG_cont.continuousAt.tendsto.comp hlim_arg).const_mul (f x)).congr'
            (hK_eq.mono fun _ h => h.symm)
      · have hopen : ∀ᶠ p in 𝓝[Icc (1 / 2 : ℝ) 1] p₀, s / p < x := by
          have hc : ContinuousAt (fun p : ℝ => s / p) p₀ :=
            continuousAt_const.div continuousAt_id hp0_pos.ne'
          exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto |>.eventually (gt_mem_nhds hgt)
        have hK0 : K p₀ x = 0 := by
          by_cases h1 : p₀ = 1
          · subst h1; simp [K, not_le.mpr (by simpa using hgt)]
          · simp [K, h1, not_lt.mpr hgt.le]
        rw [hK0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hopen] with p hp
        by_cases h1 : p = 1
        · subst h1; simp [K, not_le.mpr (by simpa using hp)]
        · simp [K, h1, not_lt.mpr hp.le]
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (hFK p hp).symm
  · -- Differentiability on (1/2, 1): split at s/p, tail O((q-p)^2), DCT, split at s, substitute.
    intro p hp
    have hp0 : 0 < p := by linarith [hp.1]
    have h1mp : 0 < 1 - p := by linarith [hp.2]
    set δ := min (p - 1 / 2) (1 - p) / 2
    have hδ : 0 < δ := by dsimp [δ]; exact half_pos (lt_min (by linarith [hp.1]) h1mp)
    have hmem_Ioo : ∀ q ∈ Metric.ball p δ, 1 / 2 < q ∧ q < 1 := by
      intro q hq
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
      have h1 : δ ≤ (p - 1 / 2) / 2 := by dsimp [δ]; gcongr; exact min_le_left _ _
      have h2 : δ ≤ (1 - p) / 2 := by dsimp [δ]; gcongr; exact min_le_right _ _
      constructor <;> linarith
    have hsp_pos : 0 < s / p := div_pos hs hp0
    let M : ℝ → ℝ := fun q => ∫ x in (0 : ℝ)..(s / p), f x * G ((s - q * x) / (1 - q))
    let R : ℝ → ℝ := fun q => ∫ x in (s / p)..(s / q), f x * G ((s - q * x) / (1 - q))
    have hF_split : F =ᶠ[𝓝 p] fun q => M q + R q := by
      filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
      obtain ⟨hq1, hq2⟩ := hmem_Ioo q hq
      have hq0 : 0 < q := by linarith
      rw [show F q = ∫ x in (0 : ℝ)..(s / q), f x * G ((s - q * x) / (1 - q)) from
        cdf_pair_formula hchar hs hq0 hq2]
      have hcont_q : Continuous (fun x : ℝ => f x * G ((s - q * x) / (1 - q))) :=
        hf_cont.mul (hG_cont.comp (by fun_prop))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_q.intervalIntegrable 0 (s / p))
        (hcont_q.intervalIntegrable (s / p) (s / q))).symm
    have hR_deriv : HasDerivAt R 0 p := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hR0 : R p = 0 := by simp [R]
      set C0 := (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * (4 * s) ^ 2
      have hden_pos : 0 < 1 - (p + δ) := by
        have : δ ≤ (1 - p) / 2 := by dsimp [δ]; gcongr; exact min_le_right _ _
        linarith
      have hbd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖h⁻¹ • (R (p + h) - R p)‖ ≤ C0 * |h| := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)) self_mem_nhdsWithin]
          with h hh
        have hlt_h : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh.1
        have hball : p + h ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, Real.dist_eq]; simpa using hlt_h
        obtain ⟨hq1, hq2⟩ := hmem_Ioo (p + h) hball
        set q := p + h
        have hq0 : 0 < q := by linarith
        have h1mq : 0 < 1 - q := by linarith
        have h1mq_ge : 1 - (p + δ) ≤ 1 - q := by
          linarith [(abs_lt.mp hlt_h).2]
        have hdiff_sp : |s / q - s / p| ≤ 4 * s * |h| := by
          have : s / q - s / p = s * (p - q) / (q * p) := by field_simp [hq0.ne', hp0.ne']
          rw [this, abs_div, abs_mul, abs_of_pos hs, abs_of_pos (mul_pos hq0 hp0),
            show p - q = -h by dsimp [q]; ring, abs_neg]
          have hqp : (1 / 4 : ℝ) ≤ q * p := by nlinarith [hp.1]
          calc s * |h| / (q * p) ≤ s * |h| / (1 / 4) := by gcongr
            _ = 4 * s * |h| := by ring
        have hG_lip : ∀ u : ℝ, |G u| ≤ (2 / Real.pi) * |u| := by
          intro u
          have : G u = ∫ y in (0 : ℝ)..u, f y := rfl
          rw [this, ← Real.norm_eq_abs]
          calc ‖∫ y in (0 : ℝ)..u, f y‖
              ≤ (2 / Real.pi) * |u - 0| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => by
                  rw [Real.norm_eq_abs]; exact hf_bd y
            _ = (2 / Real.pi) * |u| := by simp
        have hint_bd : ∀ x ∈ Set.uIoc (s / p) (s / q),
            ‖f x * G ((s - q * x) / (1 - q))‖ ≤
              (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p| := by
          intro x hx
          have hdist_x : |s / q - x| ≤ |s / q - s / p| := by
            rw [Set.mem_uIoc] at hx
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          have harg : |(s - q * x) / (1 - q)| ≤ (1 / (1 - (p + δ))) * |s / q - s / p| := by
            rw [show s - q * x = q * (s / q - x) by field_simp [hq0.ne'],
              abs_div, abs_mul, abs_of_pos hq0, abs_of_pos h1mq]
            have hqle1 : q ≤ 1 := hq2.le
            calc q * |s / q - x| / (1 - q)
                ≤ 1 * |s / q - s / p| / (1 - q) := by gcongr
              _ = (1 / (1 - q)) * |s / q - s / p| := by ring
              _ ≤ (1 / (1 - (p + δ))) * |s / q - s / p| := by gcongr
          rw [Real.norm_eq_abs, abs_mul]
          calc |f x| * |G ((s - q * x) / (1 - q))|
              ≤ (2 / Real.pi) * ((2 / Real.pi) * |(s - q * x) / (1 - q)|) :=
                mul_le_mul (hf_bd x) (hG_lip _) (abs_nonneg _) (by positivity)
            _ ≤ (2 / Real.pi) * ((2 / Real.pi) * ((1 / (1 - (p + δ))) * |s / q - s / p|)) := by
                gcongr
            _ = (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p| := by ring
        have hR_le : |R q| ≤ (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p| ^ 2 := by
          rw [← Real.norm_eq_abs]
          calc ‖R q‖
              ≤ ((2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p|) * |s / q - s / p| :=
                intervalIntegral.norm_integral_le_of_norm_le_const hint_bd
            _ = (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p| ^ 2 := by ring
        have hsq : |s / q - s / p| ^ 2 ≤ (4 * s) ^ 2 * |h| ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hdiff_sp 2
          simpa [mul_pow] using this
        have hR_le2 : |R q| ≤ C0 * |h| ^ 2 := by
          calc |R q| ≤ (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * |s / q - s / p| ^ 2 := hR_le
            _ ≤ (2 / Real.pi) ^ 2 * (1 / (1 - (p + δ))) * ((4 * s) ^ 2 * |h| ^ 2) := by gcongr
            _ = C0 * |h| ^ 2 := by dsimp [C0]; ring
        have hh_pos : 0 < |h| := abs_pos.mpr hh.2
        rw [hR0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |h|⁻¹ * |R q| ≤ |h|⁻¹ * (C0 * |h| ^ 2) := by gcongr
          _ = C0 * |h| := by field_simp [hh_pos.ne']
      exact squeeze_zero_norm' hbd
        (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul C0))
    have hM_deriv : HasDerivAt M
        (∫ x in (0 : ℝ)..(s / p), (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) p := by
      have hden_pos : 0 < 1 - (p + δ) := by
        have : δ ≤ (1 - p) / 2 := by dsimp [δ]; gcongr; exact min_le_right _ _
        linarith
      let K' : ℝ → ℝ → ℝ := fun q x =>
        (s - x) * f x * f ((s - q * x) / (1 - q)) / (1 - q) ^ 2
      have hbound : ∀ q ∈ Metric.ball p δ, ∀ x ∈ Ioc (0 : ℝ) (s / p),
          ‖K' q x‖ ≤ (3 * s) * (2 / Real.pi) ^ 2 / (1 - (p + δ)) ^ 2 := by
        intro q hq x hx
        have h1mq : 1 - (p + δ) ≤ 1 - q := by
          have : |q - p| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq
          linarith [(abs_lt.mp this).2]
        have hsx : |s - x| ≤ 3 * s := by
          rw [abs_le]
          have : s / p ≤ 2 * s := by rw [div_le_iff₀ hp0]; nlinarith [hp.1]
          constructor <;> linarith [hx.1, hx.2]
        rw [Real.norm_eq_abs]
        dsimp only [K']
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (by linarith : 0 < 1 - q))]
        have hnum : |s - x| * |f x| * |f ((s - q * x) / (1 - q))| ≤
            (3 * s) * (2 / Real.pi) * (2 / Real.pi) :=
          mul_le_mul (mul_le_mul hsx (hf_bd x) (abs_nonneg _) (by positivity))
            (hf_bd _) (abs_nonneg _) (by positivity)
        have hden : (1 - (p + δ)) ^ 2 ≤ (1 - q) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le h1mq 2
        calc |s - x| * |f x| * |f ((s - q * x) / (1 - q))| / (1 - q) ^ 2
            ≤ (3 * s) * (2 / Real.pi) * (2 / Real.pi) / (1 - (p + δ)) ^ 2 := by
              exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hden_pos) hden
          _ = (3 * s) * (2 / Real.pi) ^ 2 / (1 - (p + δ)) ^ 2 := by ring
      have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun q x => f x * G ((s - q * x) / (1 - q)))
        (F' := K')
        (bound := fun _ => (3 * s) * (2 / Real.pi) ^ 2 / (1 - (p + δ)) ^ 2)
        (μ := volume.restrict (Ioc (0 : ℝ) (s / p)))
        (Metric.ball_mem_nhds p hδ)
        (Eventually.of_forall fun q => (hf_cont.mul (hG_cont.comp (by fun_prop))).aestronglyMeasurable)
        ((hf_cont.mul (hG_cont.comp (by fun_prop))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (((continuous_const.sub continuous_id).mul hf_cont |>.mul
          (hf_cont.comp (by fun_prop)) |>.div_const _).aestronglyMeasurable)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx q hq
          exact hbound q hq x hx)
        (integrableOn_const (by simp [Real.volume_Ioc] : volume (Ioc (0 : ℝ) (s / p)) ≠ ⊤))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _ q hq
          have h1mq : 0 < 1 - q := by linarith [(hmem_Ioo q hq).2]
          have harg : HasDerivAt (fun r : ℝ => (s - r * x) / (1 - r))
              ((s - x) / (1 - q) ^ 2) q := by
            have hnum : HasDerivAt (fun r : ℝ => s - r * x) (-x) q := by
              have := (hasDerivAt_const q s).fun_sub ((hasDerivAt_id q).mul_const x)
              simpa using this
            have hden : HasDerivAt (fun r : ℝ => 1 - r) (-1) q := by
              have := (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)
              simpa using this
            have hq_div := hnum.fun_div hden h1mq.ne'
            have hval : (-x * (1 - q) - (s - q * x) * -1) / (1 - q) ^ 2 = (s - x) / (1 - q) ^ 2 := by
              ring
            rwa [hval] at hq_div
          have hcomp := ((hG_deriv ((s - q * x) / (1 - q))).comp q harg).const_mul (f x)
          have hval2 : f x * (f ((s - q * x) / (1 - q)) * ((s - x) / (1 - q) ^ 2)) = K' q x := by
            dsimp only [K']; ring
          rwa [hval2] at hcomp)
      have hMeq : M = fun q => ∫ x in Ioc (0 : ℝ) (s / p), f x * G ((s - q * x) / (1 - q)) := by
        ext q; exact intervalIntegral.integral_of_le hsp_pos.le
      rw [hMeq, intervalIntegral.integral_of_le hsp_pos.le]
      exact hres.2
    have hsplit_eq : (∫ x in (0 : ℝ)..(s / p),
        (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) = A (1 - p) - A p := by
      have hs_lt_sp : s < s / p := by rw [lt_div_iff₀ hp0]; nlinarith [hp.2]
      have hcont_d : Continuous (fun x : ℝ =>
          (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) :=
        ((continuous_const.sub continuous_id).mul hf_cont |>.mul
          (hf_cont.comp (by fun_prop)) |>.div_const _)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.intervalIntegrable 0 s) (hcont_d.intervalIntegrable s (s / p))]
      have hleft : (∫ x in (0 : ℝ)..s,
          (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) = A (1 - p) := by
        dsimp only [A]
        congr 1; ext x
        have : x + (s - x) / (1 - p) = (s - p * x) / (1 - p) := by field_simp [h1mp.ne']; ring
        rw [this]
      have hright : (∫ x in s..(s / p),
          (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) = -A p := by
        set c : ℝ := -((1 - p) / p)
        have hc_ne : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero h1mp.ne' hp0.ne')
        have htop : c * s + s / p = s := by dsimp [c]; field_simp [hp0.ne']; ring
        have haff := intervalIntegral.integral_comp_mul_add
          (fun x : ℝ => (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2)
          (a := 0) (b := s) (c := c) (d := s / p) hc_ne
        rw [mul_zero, zero_add, htop, smul_eq_mul] at haff
        have hrev : (∫ x in (s / p)..s,
            (s - x) * f x * f ((s - p * x) / (1 - p)) / (1 - p) ^ 2) =
            c * ∫ y in (0 : ℝ)..s,
              (s - (c * y + s / p)) * f (c * y + s / p) *
                f ((s - p * (c * y + s / p)) / (1 - p)) / (1 - p) ^ 2 := by
          have := congrArg (fun z => c * z) haff
          rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul] at this
          exact this.symm
        dsimp only [A]
        rw [intervalIntegral.integral_symm (s / p) s, hrev,
          show c = -((1 - p) / p) from rfl, neg_mul, neg_inj,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro y _
        have ha1 : -((1 - p) / p) * y + s / p = y + (s - y) / p := by field_simp [hp0.ne']; ring
        have ha2 : (s - p * (y + (s - y) / p)) / (1 - p) = y := by
          field_simp [hp0.ne', h1mp.ne']; ring
        have ha3 : s - (y + (s - y) / p) = -((1 - p) / p) * (s - y) := by
          field_simp [hp0.ne']; ring
        dsimp only [c]
        rw [ha1, ha2, ha3]
        field_simp [hp0.ne', h1mp.ne']
      rw [hleft, hright]; ring
    have hsum : HasDerivAt (fun q => M q + R q) (A (1 - p) - A p) p := by
      simpa [hsplit_eq] using hM_deriv.fun_add hR_deriv
    exact hsum.congr_of_eventuallyEq hF_split
