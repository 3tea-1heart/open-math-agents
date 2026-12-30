import OMAStatements.S_mo_421032_c2
namespace OMA.P_mo_421032_c2
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def W (s q x t : ℝ) : ℝ :=
  t ^ (s - 1) * Real.exp ((1 - q) * t) * Real.exp (-(x * (Real.exp t - 1)))

noncomputable def Phi (s q x : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (W s q x t)

noncomputable def pw (k : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ k / (k.factorial : ℝ)

lemma meas_W (s q : ℝ) : Measurable (fun p : ℝ × ℝ => W s q p.1 p.2) := by
  unfold W; fun_prop

lemma meas_Phi (s q : ℝ) : Measurable (Phi s q) := by
  unfold Phi
  exact Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (W s q p.1 p.2))
    (meas_W s q).ennreal_ofReal

lemma meas_pw (k : ℕ) : Measurable (pw k) := by unfold pw; fun_prop

lemma meas_pg (k : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x => ENNReal.ofReal (pw k x) * g x) := (meas_pw k).ennreal_ofReal.mul hg

lemma gam {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x ^ (a - 1) * Real.exp (-(r * x)))
      = ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Real.Gamma a := by
    have := Real.Gamma_pos_of_pos ha
    positivity
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_integral_ne_zero (by rw [h]; exact hpos.ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : (0:ℝ) < x := hx
    simp only [Pi.zero_apply]; positivity

lemma inner (k : ℕ) (t : ℝ) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x * Real.exp (-(x * (Real.exp t - 1))))
      = ENNReal.ofReal (Real.exp (-((k + 1) * t))) := by
  have hk : (0:ℝ) < k.factorial := by positivity
  have h1 : ∀ x ∈ Ioi (0:ℝ), ENNReal.ofReal (pw k x * Real.exp (-(x * (Real.exp t - 1))))
      = ENNReal.ofReal (1 / (k.factorial : ℝ)) *
        ENNReal.ofReal (x ^ (((k:ℝ) + 1) - 1) * Real.exp (-(Real.exp t * x))) := by
    intro x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.exp (-(Real.exp t * x)) = Real.exp (-x) * Real.exp (-(x * (Real.exp t - 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [add_sub_cancel_right, Real.rpow_natCast, this, pw]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_const_mul _ (by fun_prop),
    gam (by positivity) (Real.exp_pos t), ← ENNReal.ofReal_mul (by positivity), Real.Gamma_nat_eq_factorial]
  congr 1
  have : (1 / Real.exp t) ^ ((k:ℝ) + 1) = Real.exp (-((k + 1) * t)) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_mul]; congr 1; ring
  rw [this]; field_simp

lemma mix (s q : ℝ) (k : ℕ) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * Phi s q x
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-((k + q) * t))) := by
  have h1 : ∀ x : ℝ, ENNReal.ofReal (pw k x) * Phi s q x
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * ENNReal.ofReal (W s q x t) := by
    intro x
    rw [Phi, lintegral_const_mul]
    exact ((meas_W s q).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht : (0:ℝ) < t := ht
    have h2 : ∀ x ∈ Ioi (0:ℝ), ENNReal.ofReal (pw k x) * ENNReal.ofReal (W s q x t)
        = ENNReal.ofReal (t ^ (s - 1) * Real.exp ((1 - q) * t)) *
          ENNReal.ofReal (pw k x * Real.exp (-(x * (Real.exp t - 1)))) := by
      intro x hx
      have hx : (0:ℝ) < x := hx
      rw [← ENNReal.ofReal_mul (by unfold pw; positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; unfold W; ring
    dsimp only
    rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul, inner,
      ← ENNReal.ofReal_mul (by positivity)]
    · congr 1
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · have := meas_pw k
      fun_prop
  · exact (((meas_pw k).comp measurable_fst).ennreal_ofReal.mul
      (meas_W s q).ennreal_ofReal).aemeasurable

lemma mix' {s q : ℝ} (hs : 1 < s) (k : ℕ) (hq : 0 < k + q) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * Phi s q x
      = ENNReal.ofReal (Real.Gamma s * ((k:ℝ) + q) ^ (-s)) := by
  rw [mix, gam (by linarith) hq]
  congr 1
  rw [one_div, Real.inv_rpow hq.le, Real.rpow_neg hq.le, mul_comm]

lemma mix0 {s : ℝ} (hs : 1 < s) :
    ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw 0 x) * Phi s 0 x = ⊤ := by
  rw [mix, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ t in Ioi (1:ℝ), 1 := by simp
    _ ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(((0:ℕ) + (0:ℝ)) * t))) := by
        refine setLIntegral_mono' measurableSet_Ioi ?_
        intro t ht
        have ht : (1:ℝ) < t := ht
        have := Real.one_le_rpow ht.le (by linarith : 0 ≤ s - 1)
        simpa using this
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

lemma tsum_pw (x : ℝ) : HasSum (fun k => pw k x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun ?_
  intro k; unfold pw; ring

lemma pw_nonneg (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ pw k x := by unfold pw; positivity

lemma mass (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in Ioi (0:ℝ), g x = ∑' k, ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * g x := by
  rw [← lintegral_tsum (fun k => (meas_pg k hg).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  dsimp only
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => pw_nonneg k hx)
    (tsum_pw x).summable, (tsum_pw x).tsum_eq]
  simp

lemma summ {s q : ℝ} (hs : 1 < s) (hq : 0 < q) : Summable (fun j : ℕ => ((j:ℝ) + q) ^ (-s)) := by
  refine ((Real.summable_one_div_nat_add_rpow q s).2 hs).congr ?_
  intro j
  have : 0 < (j:ℝ) + q := by positivity
  rw [abs_of_pos this, Real.rpow_neg this.le, one_div]

lemma part1 (s q : ℝ) (hs : 1 < s) (hq : 0 < q) : ∃ f : ℝ → ℝ, (Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    ∫ x in Ioi (0:ℝ), f x = 1) ∧ ∀ k : ℕ, ∫ x in Ioi (0:ℝ), pw k x * f x
      = ((k:ℝ) + q) ^ (-s) / ∑' j : ℕ, ((j:ℝ) + q) ^ (-s) := by
  set Z := ∑' j : ℕ, ((j:ℝ) + q) ^ (-s) with hZ
  have hp : ∀ k : ℕ, 0 < (k:ℝ) + q := fun k => by positivity
  have hZ0 : 0 < Z := (summ hs hq).tsum_pos (fun k => (Real.rpow_pos_of_pos (hp k) _).le) 0
    (Real.rpow_pos_of_pos (hp 0) _)
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
  have hm : ∫⁻ x in Ioi (0:ℝ), Phi s q x = ENNReal.ofReal (Real.Gamma s * Z) := by
    rw [mass _ (meas_Phi s q)]
    simp_rw [fun k => mix' hs k (hp k)]
    rw [← ENNReal.ofReal_tsum_of_nonneg _ ((summ hs hq).mul_left _), tsum_mul_left]
    intro k
    have := Real.rpow_pos_of_pos (hp k) (-s)
    positivity
  have hfin : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), Phi s q x < ⊤ :=
    ae_lt_top (meas_Phi s q) (by rw [hm]; exact ENNReal.ofReal_ne_top)
  have key : ∀ k : ℕ, ∫ x in Ioi (0:ℝ), pw k x * (Phi s q x).toReal
      = Real.Gamma s * ((k:ℝ) + q) ^ (-s) := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae]
    · have : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x * (Phi s q x).toReal)
          = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw k x) * Phi s q x := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfin, ae_restrict_mem measurableSet_Ioi] with x h1 h2
        rw [ENNReal.ofReal_mul (pw_nonneg k h2), ENNReal.ofReal_toReal h1.ne]
      rw [this, mix' hs k (hp k), ENNReal.toReal_ofReal]
      have := Real.rpow_pos_of_pos (hp k) (-s)
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h2
      exact mul_nonneg (pw_nonneg k h2) ENNReal.toReal_nonneg
    · exact ((meas_pw k).mul (meas_Phi s q).ennreal_toReal).aestronglyMeasurable
  refine ⟨fun x => (Phi s q x).toReal / (Real.Gamma s * Z), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (meas_Phi s q).ennreal_toReal.div_const _
  · intro x; positivity
  · rw [integral_div, integral_toReal (meas_Phi s q).aemeasurable hfin, hm,
      ENNReal.toReal_ofReal (by positivity), div_self (by positivity)]
  · intro k
    simp_rw [← mul_div_assoc]
    rw [integral_div, key]
    field_simp

noncomputable def nu (g : ℝ → ℝ≥0∞) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (x * Real.exp (-x)) * g x)

lemma meas_w (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun x => ENNReal.ofReal (x * Real.exp (-x)) * g x) := by fun_prop

lemma expand (g : ℝ → ℝ≥0∞) (hg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) =
      ∑' n : ℕ, ENNReal.ofReal (t ^ n * (n + 1)) *
        ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * g x := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ (meas_w g hg) (by fun_prop)]
  rw [tsum_congr (fun n : ℕ => (lintegral_const_mul (μ := volume.restrict (Ioi (0:ℝ)))
    (ENNReal.ofReal (t ^ n * (n + 1))) (meas_pg (n+1) hg)).symm),
    ← lintegral_tsum (fun k => ((meas_pg (k+1) hg).const_mul _).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have hx : (0:ℝ) < x := hx
  simp only [Pi.mul_apply]
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  have h := ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * x)).mul_left (x * Real.exp (-x)))
  rw [← Real.exp_eq_exp_ℝ] at h
  have h' : HasSum (fun n : ℕ => t ^ n * (n + 1) * pw (n+1) x)
      (x * Real.exp (-x) * Real.exp (t * x)) := by
    refine h.congr_fun ?_
    intro n; unfold pw
    rw [Nat.factorial_succ, mul_pow, pow_succ x n]; push_cast
    have : (0:ℝ) < n.factorial := by positivity
    field_simp
  have h3 : ∀ n : ℕ, ENNReal.ofReal (t ^ n * (n + 1)) * ENNReal.ofReal (pw (n+1) x)
      = ENNReal.ofReal (t ^ n * (n + 1) * pw (n+1) x) := fun n =>
    (ENNReal.ofReal_mul (by positivity)).symm
  simp_rw [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ h'.summable, h'.tsum_eq,
    ENNReal.ofReal_mul (p := x * Real.exp (-x)) (by positivity)]
  · ring
  · intro n; exact mul_nonneg (by positivity) (pw_nonneg _ hx)

lemma fin_exp (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hfin : ∫⁻ x in Ioi (0:ℝ), g x ≠ ⊤)
    {t : ℝ} (ht : t < 1) : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) ≠ ⊤ := by
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ (meas_w g hg) (by fun_prop)]
  have : ∫⁻ x in Ioi (0:ℝ), ((fun x => ENNReal.ofReal (x * Real.exp (-x)) * g x) *
      fun x => ENNReal.ofReal (Real.exp (t * x))) x
      ≤ ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (1 / (1 - t)) * g x := by
    refine setLIntegral_mono' measurableSet_Ioi ?_
    intro x hx
    have hx : (0:ℝ) < x := hx
    simp only [Pi.mul_apply]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have h1 : (1 - t) * x + 1 ≤ Real.exp ((1 - t) * x) := Real.add_one_le_exp _
    have h2 : x * Real.exp (-x) * Real.exp (t * x) = x / Real.exp ((1 - t) * x) := by
      rw [mul_assoc, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    rw [h2, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
    linarith
  refine ne_top_of_le_ne_top ?_ this
  rw [lintegral_const_mul _ hg]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

lemma integ_exp (μ : Measure ℝ) {t : ℝ} (h : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ ≠ ⊤) :
    Integrable (fun x => Real.exp (t * x)) μ := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact h.lt_top

lemma mgf_l (μ : Measure ℝ) (t : ℝ) :
    mgf id μ t = (∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂μ).toReal := by
  unfold mgf
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rfl
  · exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  · fun_prop

lemma uniq (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfin : ∫⁻ x in Ioi (0:ℝ), f x ≠ ⊤)
    (h : ∀ n : ℕ, ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * f x
      = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * g x) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), f x = g x := by
  have hE : ∀ t : ℝ, 0 ≤ t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu f)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(nu g) := by
    intro t ht
    rw [expand f hf ht, expand g hg ht]; simp_rw [h]
  have m0 : ∀ μ : Measure ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (0 * x)) ∂μ = μ univ := by
    intro μ; simp
  have hf1 : (nu f) univ ≠ ⊤ := by rw [← m0]; exact fin_exp f hf hfin one_pos
  have hg1 : (nu g) univ ≠ ⊤ := by
    rw [← m0, ← hE 0 le_rfl]; exact fin_exp f hf hfin one_pos
  have : IsFiniteMeasure (nu f) := ⟨hf1.lt_top⟩
  have : IsFiniteMeasure (nu g) := ⟨hg1.lt_top⟩
  have supp : ∀ k : ℝ → ℝ≥0∞, ∀ᵐ x ∂(nu k), 0 < x := by
    intro k
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hIf : ∀ t < 1, Integrable (fun x => Real.exp (t * x)) (nu f) := fun t ht =>
    integ_exp _ (fin_exp f hf hfin ht)
  have hIg : ∀ t < 1, Integrable (fun x => Real.exp (t * x)) (nu g) := by
    intro t ht
    rcases le_or_gt 0 t with h0 | h0
    · exact integ_exp _ (by rw [← hE t h0]; exact fin_exp f hf hfin ht)
    · refine Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop) ?_
      filter_upwards [supp g] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith)
  have hsf : Iio (1:ℝ) ⊆ interior (integrableExpSet id (nu f)) :=
    interior_maximal (fun t ht => hIf t ht) isOpen_Iio
  have hsg : Iio (1:ℝ) ⊆ interior (integrableExpSet id (nu g)) :=
    interior_maximal (fun t ht => hIg t ht) isOpen_Iio
  have hpos : ∀ t : ℝ, 0 ≤ t → mgf id (nu f) t = mgf id (nu g) t := by
    intro t ht; rw [mgf_l, mgf_l, hE t ht]
  have hloc : EqOn (mgf id (nu f)) (mgf id (nu g)) (Iio 1) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_mgf.mono hsf) (analyticOnNhd_mgf.mono hsg) isPreconnected_Iio
      (z₀ := 1/2) (by norm_num) ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with t ht
    exact hpos t (le_of_lt ht)
  have hmgf : mgf id (nu f) = mgf id (nu g) := by
    funext t
    rcases le_or_gt 0 t with h0 | h0
    · exact hpos t h0
    · exact hloc (by simp only [mem_Iio]; linarith)
  have hz : nu f = 0 ↔ nu g = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← m0, ← m0, hE 0 le_rfl]
  have hc := eqOn_complexMGF_of_mgf' hmgf hz
  have hnu : nu f = nu g := by
    apply Measure.ext_of_charFun
    funext t
    rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
    apply hc
    have : (0:ℝ) ∈ interior (integrableExpSet id (nu f)) := hsf (by norm_num)
    simpa using this
  have hae := (withDensity_eq_iff (meas_w f hf).aemeasurable (meas_w g hg).aemeasurable (by
    have := hf1
    rwa [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this)).1 hnu
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have hx0 : (0:ℝ) < x := hx0
  exact (ENNReal.mul_right_inj (by simp; positivity) ENNReal.ofReal_ne_top).1 hx

lemma part2 (s : ℝ) (hs : 1 < s) : ¬ ∃ f : ℝ → ℝ, (Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    ∫ x in Ioi (0:ℝ), f x = 1) ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ∫ x in Ioi (0:ℝ), pw k x * f x = c * (k:ℝ) ^ (-s) := by
  rintro ⟨f, ⟨hf, hf0, hf1⟩, c, hc, h⟩
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
  have hint : Integrable f (volume.restrict (Ioi (0:ℝ))) :=
    Integrable.of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hfl : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0), hf1]; simp
  have hu := uniq (fun x => ENNReal.ofReal (f x))
    (fun x => ENNReal.ofReal (c / Real.Gamma s) * Phi s 0 x) hf.ennreal_ofReal
    ((meas_Phi s 0).const_mul _) (by rw [hfl]; exact ENNReal.one_ne_top) (by
      intro n
      have hn : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hr := Real.rpow_pos_of_pos hn (-s)
      have e1 : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw (n+1) x) * ENNReal.ofReal (f x)
          = ENNReal.ofReal (c * ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
        rw [← h (n+1) (by omega), ofReal_integral_eq_lintegral_ofReal]
        · refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro x hx
          exact (ENNReal.ofReal_mul (pw_nonneg _ hx)).symm
        · exact Integrable.of_integral_ne_zero (by rw [h (n+1) (by omega)]; positivity)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h2
          exact mul_nonneg (pw_nonneg _ h2) (hf0 x)
      rw [e1]
      simp_rw [mul_left_comm (ENNReal.ofReal (pw (n+1) _))]
      rw [lintegral_const_mul _ (meas_pg _ (meas_Phi s 0)),
        mix' hs (n+1) (by simpa using hn), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [add_zero]; field_simp)
  have h1 : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw 0 x) * ENNReal.ofReal (f x) = ⊤ := by
    have : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw 0 x) * ENNReal.ofReal (f x)
        = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (c / Real.Gamma s) *
          (ENNReal.ofReal (pw 0 x) * Phi s 0 x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hu] with x hx
      rw [hx, mul_left_comm]
    rw [this, lintegral_const_mul _ (meas_pg _ (meas_Phi s 0)), mix0 hs]
    exact ENNReal.mul_top (by simp; positivity)
  have h2 : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (pw 0 x) * ENNReal.ofReal (f x)
      ≤ ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) := by
    refine setLIntegral_mono' measurableSet_Ioi ?_
    intro x hx
    have hx : (0:ℝ) < x := hx
    have : ENNReal.ofReal (pw 0 x) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]; simp [pw, hx.le]
    exact mul_le_of_le_one_left' this
  rw [h1, hfl] at h2
  exact absurd h2 (by simp)

end OMA.P_mo_421032_c2

theorem OMA.solution : type_of% @OMA.S_mo_421032_c2.main := by
  exact ⟨fun s q hs hq => OMA.P_mo_421032_c2.part1 s q hs hq, fun s hs => OMA.P_mo_421032_c2.part2 s hs⟩
