import OMAStatements.S_mo_220144
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set MeasureTheory Filter OMA.S_mo_220144
open scoped Topology ENNReal

namespace OMA.MoAux

lemma kernel_bounds {t : ℝ} (ht : 0 < t) : 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1 := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hd : 0 < 1 - Real.exp (-t) := sub_pos.mpr hlt
  have ha : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hb : (1+t) * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t), one_mul]
    linarith [Real.add_one_le_exp t]
  unfold digammaKernel
  constructor
  · exact sub_nonneg.mpr ((one_div_le_one_div ht hd).mpr ha)
  · rw [sub_le_iff_le_add, ← div_self ht.ne', ← add_div, div_self ht.ne', add_comm,
      div_le_div_iff₀ hd ht]
    nlinarith only [hb]

lemma term_nonneg {p : ℝ} (hp : 0 < p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ convolutionTerm p n t := by
  induction n generalizing t with
  | zero => rw [convolutionTerm]; positivity
  | succ n ih =>
    rw [convolutionTerm]
    apply setIntegral_nonneg measurableSet_Ioo
    intro u hu
    exact mul_nonneg (ih (sub_pos.mpr hu.2)) (kernel_bounds hu.1).1

lemma power_integral {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    IntegrableOn (fun u => (t-u) ^ (a-1)) (Ioo 0 t) ∧
    (∫ u in Ioo 0 t, (t-u) ^ (a-1)) = t ^ a / a := by
  constructor
  · have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := a-1)
      (by linarith : -1 < a-1)
    have h' := h.comp_sub_left t
    rw [sub_self, sub_zero] at h'
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h'.symm).mono_set Ioo_subset_Ioc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ (a-1)), sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith : -1 < a-1)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

lemma term_bound {p : ℝ} (hp : 0 < p) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    convolutionTerm p n t ≤ t ^ (p + (n : ℝ) - 1) / (Real.Gamma p * p ^ n) := by
  induction n generalizing t with
  | zero => simp [convolutionTerm]
  | succ n ih =>
    let d := Real.Gamma p * p ^ n
    have hd : 0 < d := by dsimp [d]; positivity
    have ha : 0 < p + (n : ℝ) := by positivity
    have hi := power_integral ht ha
    rw [convolutionTerm]
    calc
      _ ≤ ∫ u in Ioo 0 t, (t-u) ^ (p + (n : ℝ) - 1) / d := by
        apply integral_mono_of_nonneg _ (hi.1.div_const d)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact (mul_le_of_le_one_right (term_nonneg hp n (sub_pos.mpr hu.2)) (kernel_bounds hu.1).2).trans (ih (sub_pos.mpr hu.2))
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact mul_nonneg (term_nonneg hp n (sub_pos.mpr hu.2)) (kernel_bounds hu.1).1
      _ = t ^ (p + (n : ℝ)) / (d * (p + (n : ℝ))) := by
        rw [integral_div, hi.2, div_div, mul_comm d]
      _ ≤ _ := by
        rw [Nat.cast_succ, show p + ((n : ℝ) + 1) - 1 = p + n by ring, pow_succ, ← mul_assoc]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < d * p) ?_
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) hd.le

lemma term_sum {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t) := by
  have h := (Real.summable_pow_div_factorial t).mul_left (t ^ (p-1) / Real.Gamma p)
  refine h.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (term_nonneg hp n ht)) ?_
  intro n
  refine (mul_le_mul_of_nonneg_left (term_bound hp n ht) (by positivity)).trans_eq ?_
  rw [show p + (n : ℝ) - 1 = p - 1 + n by ring, Real.rpow_add ht, Real.rpow_natCast]
  field_simp

noncomputable def density (p t : ℝ) := ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n t

lemma density_nonneg {p t : ℝ} (hp : 0 < p) (ht : 0 < t) : 0 ≤ density p t :=
  tsum_nonneg (fun n => mul_nonneg (by positivity) (term_nonneg hp n ht))

lemma lap_power {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    IntegrableOn (fun t => Real.exp (-(r*t)) * t ^ (a-1)) (Ioi 0) := by
  have H := (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-x) * x ^ (a-1)) 0 hr).mpr
    (by simpa using Real.GammaIntegral_convergent ha)
  refine (H.const_mul (r ^ (a-1))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [Real.mul_rpow hr.le ht'.le]
  have hn := (Real.rpow_pos_of_pos hr (a-1)).ne'
  field_simp

lemma lap_exp {r : ℝ} (hr : 0 < r) : IntegrableOn (fun t => Real.exp (-(r*t))) (Ioi 0) := by
  simpa using lap_power hr zero_lt_one

lemma lap_kernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => Real.exp (-(r*t)) * digammaKernel t) (Ioi 0) := by
  refine (lap_exp hr).mono' (by unfold digammaKernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨ha,hb⟩ := kernel_bounds ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ha)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hb

lemma exp_image : (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
  · intro hx
    exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), by simpa using Real.exp_log hx.1⟩

lemma exp_change (F : ℝ → ℂ) :
    (IntegrableOn F (Ioo 0 1) ↔ IntegrableOn (fun t => (Real.exp (-t) : ℂ) * F (Real.exp (-t))) (Ioi 0)) ∧
    (∫ x in Ioo 0 1, F x) = ∫ t in Ioi 0, (Real.exp (-t) : ℂ) * F (Real.exp (-t)) := by
  have hd (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) (Ioi 0) t := by
    simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hi : InjOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := fun x _ y _ h => neg_injective (Real.exp_injective h)
  have a := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi F
  have b := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi F
  rw [exp_image] at a b
  simpa only [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul] using And.intro a b

lemma exp_cpow (s : ℂ) (t : ℝ) :
    (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) ^ (s - 1) = Complex.exp (-s * (t : ℂ)) := by
  nth_rw 1 [← Complex.cpow_one (x := (Real.exp (-t) : ℂ))]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), add_sub_cancel,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_neg]
  congr 1
  ring

lemma beta_exp {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    IntegrableOn (fun t => Real.exp (-(r*t)) * (1-Real.exp (-t)) ^ (b-1)) (Ioi 0) ∧
    (↑(∫ t in Ioi 0, Real.exp (-(r*t)) * (1-Real.exp (-t)) ^ (b-1)) : ℂ) =
      Complex.betaIntegral r b := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ ((r : ℂ)-1) * (1-(x : ℂ)) ^ ((b : ℂ)-1)
  have hi : IntegrableOn f (Ioo 0 1) := by
    apply IntegrableOn.mono_set _ Ioo_subset_Ioc_self
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    exact Complex.betaIntegral_convergent (by simpa) (by simpa)
  have he : EqOn (fun t => (Real.exp (-t) : ℂ) * f (Real.exp (-t)))
      (fun t => (↑(Real.exp (-(r*t)) * (1-Real.exp (-t)) ^ (b-1)) : ℂ)) (Ioi 0) := by
    intro t ht
    have h : 0 ≤ 1 - Real.exp (-t) := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).le
    dsimp [f]
    rw [← mul_assoc, exp_cpow]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow h, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg, neg_mul]
  refine ⟨?_, ?_⟩
  · have H := (integrableOn_congr_fun he measurableSet_Ioi).mp ((exp_change f).1.mp hi)
    exact H.re
  · rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    exact (integral_ofReal.symm.trans ((setIntegral_congr_fun measurableSet_Ioi he).symm.trans (exp_change f).2.symm))

lemma gamma_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n he
  have h := congrArg Complex.re he
  simp at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma beta_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun b : ℝ => Complex.betaIntegral r b -
      (↑((1/r) ^ b * Real.Gamma b) : ℂ)) (𝓝[>] 0) (𝓝 ((Real.log r : ℂ) - Complex.digamma r)) := by
  let s : ℂ := r
  have hs : 0 < s.re := by simpa [s]
  have hn := Complex.Gamma_ne_zero_of_re_pos hs
  let F := fun z : ℂ => Complex.Gamma s / Complex.Gamma (s+z) - Complex.exp (-(Real.log r : ℂ)*z)
  have h0 : F 0 = 0 := by simp [F, hn]
  have hg : HasDerivAt Complex.Gamma (deriv Complex.Gamma s) (s+0) := by simpa using (gamma_diff hs).hasDerivAt
  have hd1 := (hasDerivAt_const (0 : ℂ) (Complex.Gamma s)).div
    (hg.comp_const_add s 0) (show Complex.Gamma (s+0) ≠ 0 by simpa)
  have hd2 := (((hasDerivAt_id (0 : ℂ)).const_mul (-(Real.log r : ℂ))).cexp)
  have hd : HasDerivAt F ((Real.log r : ℂ) - Complex.digamma s) 0 := by
    convert hd1.sub hd2 using 1 <;> try rfl
    simp only [id_eq, add_zero, zero_mul, zero_sub, mul_zero, Complex.exp_zero, mul_one, one_mul,
      Complex.digamma_def, logDeriv_apply]
    field_simp
    ring
  have hd' : Tendsto (fun z : ℂ => F z / z) (𝓝[≠] 0) (𝓝 ((Real.log r : ℂ) - Complex.digamma s)) := by
    simpa only [zero_add, h0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
  have hc : Tendsto (fun b : ℝ => (b : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hh := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
      simpa only [Complex.ofReal_zero] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with b hb
      simpa using (ne_of_gt hb : b ≠ 0)
  have hga : Tendsto (fun b : ℝ => Complex.Gamma ((b : ℂ)+1)) (𝓝[>] 0) (𝓝 1) := by
    have h := (gamma_diff (show 0 < (1 : ℂ).re by norm_num)).continuousAt
    have hh : Tendsto (fun b : ℝ => (b : ℂ)+1) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      simpa only [zero_add] using (tendsto_nhdsWithin_iff.mp hc).1.add_const (1 : ℂ)
    simpa only [Function.comp_def, Complex.Gamma_one] using h.tendsto.comp hh
  have hh := hga.mul (hd'.comp hc)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with b hb
  have hb' : 0 < b := hb
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb'.ne'
  have hab := Complex.Gamma_mul_Gamma_eq_betaIntegral hs (by simpa : 0 < (b : ℂ).re)
  have hG := Complex.Gamma_ne_zero_of_re_pos (by simpa [Complex.add_re] using add_pos hs hb' : 0 < (s+(b:ℂ)).re)
  have he : Complex.exp (-(Real.log r : ℂ) * (b : ℂ)) = ↑((1/r)^b : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), Complex.ofReal_exp, Complex.ofReal_mul,
      Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub, Complex.ofReal_neg]
  dsimp [F, Function.comp_def]
  rw [Complex.Gamma_add_one _ hbC, he, Complex.ofReal_mul, ← Complex.Gamma_ofReal]
  change _ = Complex.betaIntegral s b - _
  have hab' : Complex.betaIntegral s b = Complex.Gamma s * Complex.Gamma b / Complex.Gamma (s+b) := by
    apply (eq_div_iff hG).mpr
    rw [mul_comm, ← hab]
  rw [hab']
  field_simp

lemma kernel_id {r : ℝ} (hr : 0 < r) :
    (↑(∫ t in Ioi 0, Real.exp (-(r*t)) * digammaKernel t) : ℂ) = (Real.log r : ℂ) - Complex.digamma r := by
  let F := fun b t : ℝ => Real.exp (-(r*t)) * ((1-Real.exp (-t)) ^ (b-1) - t ^ (b-1))
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have hle : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hmeas (b : ℝ) : AEStronglyMeasurable (F b) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    dsimp [F]
    fun_prop
  have hdom : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F b t‖ ≤ Real.exp (-(r*t)) := by
    filter_upwards [hpos, hle] with b hb hb1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    let a : ℝ := 1 - Real.exp (-t)
    have ha : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    have hat : a ≤ t := by dsimp [a]; linarith [Real.add_one_le_exp (-t)]
    have ha1 : a ≤ 1 := by dsimp [a]; linarith [Real.exp_pos (-t)]
    have hnn : 0 ≤ a ^ (b-1) - t ^ (b-1) := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos ha hat (by linarith))
    have he (x : ℝ) (hx : 0 < x) : x ^ (b-1) = x ^ b / x := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    change ‖Real.exp (-(r*t)) * (a ^ (b-1) - t ^ (b-1))‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hnn]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    rw [he _ ha, he _ ht']
    calc
      _ ≤ a ^ b / a - a ^ b / t := sub_le_sub_left (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow ha.le hat hb.le) ht'.le) _
      _ = a ^ b * digammaKernel t := by unfold digammaKernel; dsimp [a]; ring
      _ ≤ 1 := mul_le_one₀ (Real.rpow_le_one ha.le ha1 hb.le) (kernel_bounds ht).1 (kernel_bounds ht).2
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi 0), Tendsto (fun b => F b t) (𝓝[>] 0)
      (𝓝 (Real.exp (-(r*t)) * digammaKernel t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have ha : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    have hc : Continuous (fun b : ℝ => F b t) := by
      dsimp [F]
      fun_prop (disch := positivity)
    have h0 : F 0 t = Real.exp (-(r*t)) * digammaKernel t := by simp [F, digammaKernel, Real.rpow_neg_one, one_div]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas) hdom (lap_exp hr) hlim
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hl
  refine tendsto_nhds_unique (hc.congr' ?_) (beta_limit hr)
  filter_upwards [hpos] with b hb
  have H := beta_exp hr hb
  dsimp [Function.comp_def, F]
  simp_rw [mul_sub]
  rw [integral_sub H.1 (lap_power hr hb), Complex.ofReal_sub, H.2]
  congr 2
  conv_lhs => enter [2, t]; rw [mul_comm]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr

lemma series_integral {F : ℕ → ℝ → ℝ} {μ : Measure ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hn : ∀ᵐ t ∂μ, ∀ n, 0 ≤ F n t)
    (hs : ∀ᵐ t ∂μ, Summable fun n => F n t)
    (his : Summable fun n => ∫ t, F n t ∂μ) :
    Integrable (fun t => ∑' n, F n t) μ ∧ (∫ t, ∑' n, F n t ∂μ) = ∑' n, ∫ t, F n t ∂μ := by
  have ha (n : ℕ) : 0 ≤ᵐ[μ] F n := hn.mono (fun _ h => h n)
  have hb (n : ℕ) : (∫ t, ‖F n t‖ ∂μ) = ∫ t, F n t ∂μ :=
    integral_congr_ae ((ha n).mono (fun _ h => Real.norm_of_nonneg h))
  refine ⟨⟨(AEMeasurable.tsum (fun n => (hi n).aemeasurable)).aestronglyMeasurable, ?_⟩,
      (integral_tsum_of_summable_integral_norm hi (by simpa only [hb] using his)).symm⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ = ∫⁻ t, ∑' n, ENNReal.ofReal (F n t) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hn, hs] with t ht ht'
      rw [← ENNReal.ofReal_tsum_of_nonneg ht ht', Real.enorm_eq_ofReal (tsum_nonneg ht)]
    _ = ∑' n, ENNReal.ofReal (∫ t, F n t ∂μ) := by
      rw [lintegral_tsum (fun n => (hi n).aemeasurable.ennreal_ofReal)]
      simp_rw [ofReal_integral_eq_lintegral_ofReal (hi _) (ha _)]
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (ha n)) his]
      exact ENNReal.ofReal_lt_top

lemma lap_conv (r : ℝ) (f g : ℝ → ℝ)
    (hf : IntegrableOn (fun t => Real.exp (-(r*t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t => Real.exp (-(r*t)) * g t) (Ioi 0)) :
    let h := fun t => Real.exp (-(r*t)) * ∫ u in Ioo 0 t, f u * g (t-u)
    IntegrableOn h (Ioi 0) ∧ (∫ t in Ioi 0, h t) =
      (∫ t in Ioi 0, Real.exp (-(r*t)) * f t) * (∫ t in Ioi 0, Real.exp (-(r*t)) * g t) := by
  dsimp only
  let F := fun t => Real.exp (-(r*t)) * f t
  let G := fun t => Real.exp (-(r*t)) * g t
  have he : EqOn (fun t => Real.exp (-(r*t)) * ∫ u in Ioo 0 t, f u * g (t-u))
      (fun t => ∫ u in 0..t, F u * G (t-u)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    dsimp [F, G]
    rw [mul_mul_mul_comm, ← Real.exp_add, show -(r*u) + -(r*(t-u)) = -(r*t) by ring]
  refine ⟨(integrableOn_congr_fun he measurableSet_Ioi).mpr ?_, (setIntegral_congr_fun measurableSet_Ioi he).trans ?_⟩
  · apply (integrableOn_congr_fun _ measurableSet_Ioi).mpr
      ((integrable_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℝ)).integrableOn)
    intro t ht
    simp [posConvolution, ht, ContinuousLinearMap.mul_apply', F, G]
  · exact integral_posConvolution hf hg (ContinuousLinearMap.mul ℝ ℝ)

lemma texp (t : ℝ) : (∑' n : ℕ, t ^ n / (n.factorial : ℝ)) = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma lap_real {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (fun t => Real.exp (-(r*t)) * density p t) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(r*t)) * density p t) = (1/r)^p * Real.exp (p * ∫ t in Ioi 0, Real.exp (-(r*t)) * digammaKernel t) := by
  let k := ∫ t in Ioi 0, Real.exp (-(r*t)) * digammaKernel t
  have H (n : ℕ) : IntegrableOn (fun t => Real.exp (-(r*t)) * convolutionTerm p n t) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(r*t)) * convolutionTerm p n t) = (1/r)^p * k^n := by
    induction n with
    | zero =>
      simp only [convolutionTerm, pow_zero, mul_one, ← mul_div_assoc]
      refine ⟨(lap_power hr hp).div_const _, ?_⟩
      rw [integral_div]
      conv_lhs => enter [1, 2, t]; rw [mul_comm]
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne']
    | succ n ih =>
      have H' := lap_conv r digammaKernel (convolutionTerm p n) (lap_kernel hr) ih.1
      simp_rw [convolutionTerm, mul_comm (convolutionTerm p n _)]
      refine ⟨H'.1, ?_⟩
      rw [H'.2, ih.2, pow_succ]
      ring
  let F := fun n t => (p ^ n / (n.factorial : ℝ)) * (Real.exp (-(r*t)) * convolutionTerm p n t)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := (H n).1.const_mul _
  have he (n : ℕ) : (∫ t in Ioi 0, F n t) = (1/r)^p * ((p*k)^n / n.factorial) := by
    dsimp [F]
    rw [integral_const_mul, (H n).2, mul_pow]
    ring
  have hsum := series_integral hi ?_ ?_ (by simpa only [he] using (Real.summable_pow_div_factorial (p*k)).mul_left ((1/r)^p))
  · have hpoint (t : ℝ) : (∑' n, F n t) = Real.exp (-(r*t)) * density p t := by
      rw [density, ← tsum_mul_left]
      congr 1 with n
      dsimp [F]; ring
    simp_rw [hpoint, he, tsum_mul_left, texp] at hsum
    exact hsum
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (term_nonneg hp n ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := (term_sum hp ht).mul_left (Real.exp (-(r*t)))
    apply h.congr
    intro n
    dsimp [F]; ring

noncomputable def lap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)

lemma lap_norm (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ f t) (s : ℂ) :
    ‖Complex.exp (-s * (t : ℂ)) * (f t : ℂ)‖ = Real.exp (-(s.re*t)) * f t := by
  simp [Complex.norm_exp, Real.norm_of_nonneg ht, Complex.mul_re, neg_mul]

lemma lap_complex (f : ℝ → ℝ) (hf : ∀ {t : ℝ}, 0 < t → 0 ≤ f t)
    (hi : ∀ {r : ℝ}, 0 < r → IntegrableOn (fun t => Real.exp (-(r*t)) * f t) (Ioi 0)) :
    (∀ s : ℂ, 0 < s.re → IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) ∧
      AnalyticOnNhd ℂ (lap f) {s : ℂ | 0 < s.re} := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm : AEStronglyMeasurable f μ := by
    have h := (hi zero_lt_one).aestronglyMeasurable
    have H := (show AEStronglyMeasurable (fun t : ℝ => (Real.exp (-((1:ℝ)*t)))⁻¹) μ by fun_prop).mul h
    refine H.congr (Eventually.of_forall fun t => ?_)
    dsimp
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hmc := Complex.continuous_ofReal.comp_aestronglyMeasurable hm
  let F := fun (s : ℂ) (t : ℝ) => Complex.exp (-s * (t : ℂ)) * (f t : ℂ)
  have hF (s : ℂ) : AEStronglyMeasurable (F s) μ :=
    (show AEStronglyMeasurable (fun t : ℝ => Complex.exp (-s * (t : ℂ))) μ by fun_prop).mul hmc
  have hI (s : ℂ) (hs : 0 < s.re) : Integrable (F s) μ := by
    refine (hi hs).mono' (hF s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    exact (lap_norm f (hf ht) s).le
  refine ⟨hI, ?_⟩
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  intro s hs
  have hs' : 0 < s.re := hs
  let q := s.re / 4
  have hq : 0 < q := by dsimp [q]; positivity
  let U := {z : ℂ | 2*q < z.re}
  have hU : U ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 2*q < s.re by dsimp [q]; linarith)
  let G := fun (z : ℂ) (t : ℝ) => -(t : ℂ) * F z t
  have hG (z : ℂ) : AEStronglyMeasurable (G z) μ :=
    (show AEStronglyMeasurable (fun t : ℝ => -(t : ℂ)) μ by fun_prop).mul (hF z)
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ U, ‖G z t‖ ≤ (1/q) * (Real.exp (-(q*t)) * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht z hz
    have ht' : 0 < t := ht
    have hz' : 2*q < z.re := hz
    dsimp only [G, F]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht'.le, lap_norm f (hf ht) z]
    have ha : q * t ≤ Real.exp (q*t) := by linarith [Real.add_one_le_exp (q*t)]
    have hb : t * Real.exp (-(q*t)) ≤ 1/q := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hq]
      simpa [mul_comm] using ha
    have hft := hf ht
    calc
      _ ≤ t * (Real.exp (-(2*q*t)) * f t) := by gcongr
      _ = (t * Real.exp (-(q*t))) * (Real.exp (-(q*t)) * f t) := by
        rw [show -(2*q*t) = -(q*t) + -(q*t) by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity) hft)
  have hdiff : ∀ᵐ t ∂μ, ∀ z ∈ U, HasDerivAt (fun x => F x t) (G z t) z := by
    apply Eventually.of_forall
    intro t z _
    have H := ((((hasDerivAt_id' z).neg).mul_const (t : ℂ)).cexp).mul_const (f t : ℂ)
    have he : G z t = Complex.exp (-z * (t : ℂ)) * (-1 * (t : ℂ)) * (f t : ℂ) := by dsimp [G,F]; ring
    rw [he]
    exact H
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU (Eventually.of_forall hF)
    (hI s hs) (hG s) hbound ((hi hq).const_mul _) hdiff).2.differentiableAt.differentiableWithinAt

lemma extend_eq (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re})
    (hg : AnalyticOnNhd ℂ g {s : ℂ | 0 < s.re})
    (he : ∀ r : ℝ, 0 < r → f r = g r) : EqOn f g {s : ℂ | 0 < s.re} := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.re} := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.smul_re]
    change 0 < x.re at hx
    change 0 < y.re at hy
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hconv.isPreconnected (z₀ := 1) (by norm_num) ?_
  have h : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hh := Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))
      have hh' := hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa only [Complex.ofReal_one] using hh'
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr
      simpa using (ne_of_gt hr : r ≠ 1)
  exact h.frequently (by
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with r hr
    exact he r (zero_lt_one.trans hr))

lemma rhs_analytic (p : ℝ) : AnalyticOnNhd ℂ (fun s => Complex.exp (-(p : ℂ) * Complex.digamma s)) {s : ℂ | 0 < s.re} := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 0 < s.re} :=
    (show DifferentiableOn ℂ Complex.Gamma _ from fun _ hs => (gamma_diff hs).differentiableWithinAt).analyticOnNhd ho
  intro s hs
  have hG := hA s hs
  have hD : AnalyticAt ℂ Complex.digamma s := by
    rw [Complex.digamma_def]
    exact hG.deriv.div hG (Complex.Gamma_ne_zero_of_re_pos hs)
  exact analyticAt_cexp.comp (analyticAt_const.mul hD)

lemma lap_real_value {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    lap (density p) r = Complex.exp (-(p : ℂ) * Complex.digamma r) := by
  have h : lap (density p) r = (↑(∫ t in Ioi 0, Real.exp (-(r*t)) * density p t) : ℂ) := by
    calc
      _ = ∫ t in Ioi 0, (↑(Real.exp (-(r*t)) * density p t) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, neg_mul]
      _ = _ := integral_ofReal
  rw [h, (lap_real hp hr).2, Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hr.ne', Real.log_one, zero_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, kernel_id hr, ← Complex.exp_add]
  congr 1
  ring

lemma mellin_bridge (p : ℝ) (s : ℂ) :
    (MellinConvergent (fun x => (inverseMellin p x : ℂ)) s ↔
      IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (density p t : ℂ)) (Ioi 0)) ∧
      mellin (fun x => (inverseMellin p x : ℂ)) s = lap (density p) s := by
  let F := fun x : ℝ => (x : ℂ) ^ (s-1) * (inverseMellin p x : ℂ)
  have hz : (Ioo (0 : ℝ) 1).indicator F = F := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have h : ¬ (0 < x ∧ x < 1) := hx
      simp [F, inverseMellin, h]
  have hI : IntegrableOn F (Ioi 0) ↔ IntegrableOn F (Ioo 0 1) := by
    nth_rw 1 [← hz]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    simp only [IntegrableOn, Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  have hJ : (∫ x in Ioi 0, F x) = ∫ x in Ioo 0 1, F x := by
    nth_rw 1 [← hz]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  have hE : EqOn (fun t => (Real.exp (-t) : ℂ) * F (Real.exp (-t)))
      (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (density p t : ℂ)) (Ioi 0) := by
    intro t ht
    have hx : 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
    simp only [F, ← mul_assoc, exp_cpow, inverseMellin, if_pos hx, Real.log_exp, neg_neg, density]
  exact ⟨hI.trans ((exp_change F).1.trans (integrableOn_congr_fun hE measurableSet_Ioi)),
    hJ.trans ((exp_change F).2.trans (setIntegral_congr_fun measurableSet_Ioi hE))⟩

end OMA.MoAux

open OMA.MoAux

theorem OMA.solution : type_of% @OMA.S_mo_220144.main := by
  intro p hp
  refine ⟨fun t ht => term_sum hp ht, ?_, ?_⟩
  · intro x
    unfold inverseMellin
    split_ifs with hx
    · exact density_nonneg hp (neg_pos.mpr (Real.log_neg hx.1 hx.2))
    · exact le_rfl
  · have H := lap_complex (density p) (fun ht => density_nonneg hp ht) (fun hr => (lap_real hp hr).1)
    have E := extend_eq (lap (density p)) _ H.2 (rhs_analytic p) (fun _ hr => lap_real_value hp hr)
    intro s hs
    exact ⟨(mellin_bridge p s).1.mpr (H.1 s hs), (mellin_bridge p s).2.trans (E hs)⟩