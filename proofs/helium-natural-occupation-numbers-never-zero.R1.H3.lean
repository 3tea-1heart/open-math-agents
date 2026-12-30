import OMAReductions.R_helium_natural_occupation_numbers_never_zero_R1

-- Step helium-natural-occupation-numbers-never-zero.R1.H3: hypothesis H3 of reduction helium-natural-occupation-numbers-never-zero.R1
-- Credit: @PythonProgrammer77
-- H3 := ∀ f : E3 → ℂ, MemLp f 2 → (∃ g : ℝ → ℂ, Measurable g ∧ f =ᵐ[volume] fun y => g ‖y‖) →     (∀ k : ℕ, (∫ y, f y * (Real.exp (-‖y‖) : ℂ) * (‖y‖ : ℂ) ^ (k + 4)) = 0) →     f =ᵐ[volume] 0

open OMA.S_helium_natural_occupation_numbers_never_zero
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

/-- Exponential integrability makes the moments determining via analytic continuation. -/
lemma determinate (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : ∀ t : ℝ, t < 1 → Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hv : ∀ t : ℝ, t < 1 → Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hμ : ∀ z : ℂ, z.re < 1 → z.re ∈ interior (integrableExpSet id μ) :=
    fun _ h => interior_maximal (t := Iio 1) (fun x hx => hu x hx) isOpen_Iio h
  have hν : ∀ z : ℂ, z.re < 1 → z.re ∈ interior (integrableExpSet id ν) :=
    fun _ h => interior_maximal (t := Iio 1) (fun x hx => hv x hx) isOpen_Iio h
  have h0 : (0 : ℂ).re < 1 := by simp
  have hder : ∀ n, iteratedDeriv n (complexMGF id μ) 0 = iteratedDeriv n (complexMGF id ν) 0 := by
    intro n
    rw [iteratedDeriv_complexMGF (hμ 0 h0), iteratedDeriv_complexMGF (hν 0 h0)]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal, hm n]
  have ha : AnalyticOnNhd ℂ (complexMGF id μ) {z : ℂ | z.re < 1} :=
    fun z hz => analyticAt_complexMGF (hμ z hz)
  have hb : AnalyticOnNhd ℂ (complexMGF id ν) {z : ℂ | z.re < 1} :=
    fun z hz => analyticAt_complexMGF (hν z hz)
  have he : complexMGF id μ =ᶠ[𝓝 (0 : ℂ)] complexMGF id ν := by
    have H := (ha 0 h0).hasFPowerSeriesAt
    simp_rw [hder] at H
    filter_upwards [H.eventually_hasSum_sub,
      (hb 0 h0).hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hw using hz.unique hw
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq hb
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reLm).isPreconnected h0 he
  apply Measure.ext_of_charFun
  funext t
  simpa only [complexMGF_id_mul_I] using eq (show ((t : ℂ) * Complex.I).re < 1 by simp)

/-- A positive part can be taken before weighting by an integrable test. -/
lemma weighted_integral (μ : Measure ℝ) (h : ℝ → ℝ) (hh : Measurable h)
    (p : ℝ → ℝ) (hp : Measurable p) (hint : Integrable (fun x => h x * p x) μ) :
    Integrable p (μ.withDensity fun x => ENNReal.ofReal (h x)) := by
  rw [integrable_withDensity_iff_integrable_smul' hh.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply hint.mono (by fun_prop)
  filter_upwards with x
  rw [smul_eq_mul, ENNReal.toReal_ofReal']
  rcases le_total (h x) 0 with a|a
  · simp [max_eq_right a]
    positivity
  · simp [max_eq_left a]

/-- Apply uniqueness to the positive and negative parts separately. -/
lemma signed_zero (μ : Measure ℝ) {h : ℝ → ℝ} (hh : Measurable h) (hi : Integrable h μ)
    (he : ∀ t : ℝ, t < 1 → Integrable (fun x => h x * Real.exp (t * x)) μ)
    (hp : ∀ n : ℕ, Integrable (fun x => h x * x ^ n) μ)
    (hm : ∀ n : ℕ, (∫ x, h x * x ^ n ∂μ) = 0) : h =ᵐ[μ] 0 := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hn : Measurable (fun x => -h x) := hh.neg
  have eq : (μ.withDensity fun x => ENNReal.ofReal (h x)) =
      μ.withDensity fun x => ENNReal.ofReal (-h x) := by
    apply determinate
    · exact fun t ht => weighted_integral μ h hh _ (by fun_prop) (he t ht)
    · intro t ht
      apply weighted_integral μ (fun x => -h x) hh.neg _ (by fun_prop)
      simpa only [neg_mul] using! (he t ht).neg
    intro n
    have e1 := weighted_integral μ h hh (fun x => x ^ n) (by fun_prop) (hp n)
    have e2 := weighted_integral μ (fun x => -h x) hh.neg (fun x => x ^ n) (by fun_prop)
      (by simpa only [neg_mul] using! (hp n).neg)
    rw [integrable_withDensity_iff_integrable_smul' hh.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e1
    rw [integrable_withDensity_iff_integrable_smul' hn.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e2
    rw [integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hn.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← sub_eq_zero, ← integral_sub e1 e2, ← hm n]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul, ENNReal.toReal_ofReal', ← sub_mul]
    congr 1
    rcases le_total (h x) 0 with a|a <;> simp [a]
  have heq := (withDensity_eq_iff hh.ennreal_ofReal.aemeasurable
    hn.ennreal_ofReal.aemeasurable
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2).ne).mp eq
  filter_upwards [heq] with x hx
  have h' := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at h'
  change h x = 0
  grind

/-- Square integrability of polynomial weights with exponential decay under the radial measure. -/
lemma radial_weight (n : ℕ) (b : ℝ) (hb : 0 < b) :
    MemLp (fun x : ℝ => Real.exp (-b * x) * x ^ n) 2
      ((volume : Measure E3).map (fun y => ‖y‖)) := by
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop),
    memLp_two_iff_integrable_sq (by fun_prop)]
  apply (integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun x : ℝ => (Real.exp (-b * x) * x ^ n) ^ 2)).mpr
  let m := Module.finrank ℝ E3 - 1
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
    (s := ((m + n * 2 : ℕ) : ℝ)) (b := 2 * b) (by exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) (by positivity)
  simp only [Real.rpow_one] at h
  apply h.congr_fun _ measurableSet_Ioi
  intro x _
  simp only [Real.rpow_natCast, smul_eq_mul, pow_add, pow_mul, mul_pow,
    ← Real.exp_nat_mul]
  dsimp [m]
  ring_nf

/-- Project the complex moments onto a real component. -/
lemma moment_component (g : ℝ → ℂ) (hg : Measurable g)
    (hg2 : MemLp g 2 ((volume : Measure E3).map (fun y => ‖y‖)))
    (L : ℂ →L[ℝ] ℝ)
    (hm : ∀ n : ℕ, (∫ x, g x * (Real.exp (-x) : ℂ) * (x : ℂ) ^ (n + 4)
       ∂((volume : Measure E3).map (fun y => ‖y‖))) = 0) :
    (fun x : ℝ => L (g x) * (Real.exp (-x) * x ^ 4)) =ᵐ[(volume : Measure E3).map
       (fun y => ‖y‖)] 0 := by
  let μ := (volume : Measure E3).map (fun y => ‖y‖)
  have hi (n : ℕ) (b : ℝ) (hb : 0 < b) :
      Integrable (fun x => g x * (Real.exp (-b * x) * x ^ n : ℝ)) μ := by
    have he : MemLp (fun x : ℝ => (↑(Real.exp (-b * x) * x ^ n) : ℂ)) 2 μ := by
      apply (radial_weight n b hb).of_le (by fun_prop)
      filter_upwards with x using le_of_eq (Complex.norm_real _)
    exact hg2.integrable_mul he
  have hrL (z : ℂ) (r : ℝ) : L (z * r) = r * L z := by
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]
  have hr (n : ℕ) (b : ℝ) (hb : 0 < b) :
      Integrable (fun x => L (g x) * (Real.exp (-b * x) * x ^ n)) μ := by
    have h := L.integrable_comp (hi n b hb)
    apply h.congr
    filter_upwards with x
    simp only [hrL]
    ring
  have hp (n : ℕ) :
      Integrable (fun x => L (g x) * (Real.exp (-x) * x ^ 4) * x ^ n) μ := by
    apply (hr (n+4) 1 one_pos).congr
    filter_upwards with x
    simp only [neg_one_mul, pow_add]
    ring
  apply signed_zero μ (by fun_prop) _ _ hp
  · intro n
    have h := L.integral_comp_comm (hi (n+4) 1 one_pos)
    have hz : (∫ x, g x * (Real.exp (-(1 : ℝ) * x) * x ^ (n+4) : ℝ) ∂μ) = 0 := by
      simpa only [neg_one_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc] using hm n
    rw [hz, map_zero] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards with x
    simp only [neg_one_mul, hrL, pow_add]
    ring
  · simpa using hp 0
  · intro t ht
    apply (hr 4 (1-t) (by linarith)).congr
    filter_upwards with x
    rw [show -(1-t)*x = -x+t*x by ring, Real.exp_add]
    ring

/-- A radial orbital must vanish if all its exponential moments from order four on vanish. -/
theorem radial_unique : ∀ f : E3 → ℂ, MemLp f 2 →
    (∃ g : ℝ → ℂ, Measurable g ∧ f =ᵐ[volume] fun y => g ‖y‖) →
    (∀ k : ℕ, (∫ y, f y * (Real.exp (-‖y‖) : ℂ) * (‖y‖ : ℂ) ^ (k + 4)) = 0) →
    f =ᵐ[volume] 0 := by
  rintro f hf ⟨g, hg, heq⟩ hm
  let μ : Measure ℝ := (volume : Measure E3).map (fun y => ‖y‖)
  have hg2 : MemLp g 2 μ := (memLp_map_measure_iff hg.aestronglyMeasurable
    measurable_norm.aemeasurable).mpr (hf.ae_eq heq)
  have hm' (n : ℕ) : (∫ x, g x * (Real.exp (-x) : ℂ) * (x : ℂ) ^ (n + 4) ∂μ) = 0 := by
    unfold μ
    rw [integral_map measurable_norm.aemeasurable (by fun_prop), ← hm n]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  have hre := ae_of_ae_map measurable_norm.aemeasurable (moment_component g hg hg2 Complex.reCLM hm')
  have him := ae_of_ae_map measurable_norm.aemeasurable (moment_component g hg hg2 Complex.imCLM hm')
  have hne : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
  filter_upwards [heq, hre, him, hne] with x hx hr hi hn
  rw [hx]
  have hz : Real.exp (-‖x‖) * ‖x‖ ^ 4 ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 4 (norm_ne_zero_iff.mpr hn))
  exact Complex.ext ((mul_eq_zero.mp hr).resolve_right hz)
    ((mul_eq_zero.mp hi).resolve_right hz)

theorem OMA.solution : OMA.R_helium_natural_occupation_numbers_never_zero_R1.H3 := by
  exact radial_unique
