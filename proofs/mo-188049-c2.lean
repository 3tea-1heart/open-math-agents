import OMAStatements.S_mo_188049_c2
open MeasureTheory Set
namespace OMA.P_mo_188049_c2
open OMA.S_mo_188049_c2

lemma map_normSq : (volume : Measure ℂ).map Complex.normSq =
    ENNReal.ofReal Real.pi • (volume.restrict (Ici (0:ℝ))) := by
  have hI : ∀ b : ℝ, 0 ≤ b → (volume : Measure ℂ) (Complex.normSq ⁻¹' Iic b) = ENNReal.ofReal (Real.pi * b) := by
    intro b hb
    have : Complex.normSq ⁻¹' Iic b = Metric.closedBall (0:ℂ) (Real.sqrt b) := by
      ext z
      simp only [mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right]
      rw [Complex.normSq_eq_norm_sq, Real.le_sqrt (norm_nonneg _) hb]
    rw [this, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hb,
      mul_comm, ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hm : Measurable (Complex.normSq : ℂ → ℝ) := Complex.continuous_normSq.measurable
  symm
  have : IsLocallyFiniteMeasure (ENNReal.ofReal Real.pi • (volume.restrict (Ici (0:ℝ)))) := by
    rw [ENNReal.ofReal]
    exact inferInstanceAs (IsLocallyFiniteMeasure (Real.toNNReal Real.pi • (volume.restrict (Ici (0:ℝ)))))
  refine Measure.ext_of_Ioc _ _ ?_
  intro a b hab
  rw [Measure.map_apply hm measurableSet_Ioc, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc]
  rcases le_or_gt 0 a with ha | ha
  · have h1 : Ioc a b ∩ Ici 0 = Ioc a b := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici]; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1]⟩
    have h2 : Complex.normSq ⁻¹' Ioc a b = Complex.normSq ⁻¹' Iic b \ Complex.normSq ⁻¹' Iic a := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_sdiff, mem_Iic, not_le]; tauto
    rw [h1, h2, measure_sdiff (preimage_mono (Iic_subset_Iic.2 hab.le)) (hm measurableSet_Iic).nullMeasurableSet
      (by rw [hI a ha]; exact ENNReal.ofReal_ne_top), hI a ha, hI b (ha.trans hab.le), Real.volume_Ioc,
      ← ENNReal.ofReal_sub _ (by positivity), smul_eq_mul, ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1; ring
  · rcases le_or_gt 0 b with hb | hb
    · have h1 : Ioc a b ∩ Ici 0 = Icc 0 b := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]; constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
      have h2 : Complex.normSq ⁻¹' Ioc a b = Complex.normSq ⁻¹' Iic b := by
        ext x; simp only [mem_preimage, mem_Ioc, mem_Iic]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le ha (Complex.normSq_nonneg _), h⟩⟩
      rw [h1, h2, hI b hb, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul Real.pi_pos.le, sub_zero]
    · have h1 : Ioc a b ∩ Ici 0 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false]
        intro h; linarith [h.1.2, h.2]
      have h2 : Complex.normSq ⁻¹' Ioc a b = ∅ := by
        ext x; simp only [mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false]
        intro h; linarith [h.2, Complex.normSq_nonneg x]
      rw [h1, h2]; simp

def S (t : ℝ) : Set (ℂ × ℂ) := {v | Complex.normSq v.1 ≤ t * (Complex.normSq v.1 + Complex.normSq v.2) ∧
  Complex.normSq v.1 + Complex.normSq v.2 ≤ 1}

def T (t : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ t * (p.1 + p.2) ∧ p.1 + p.2 ≤ 1}

lemma mT (t : ℝ) : MeasurableSet (T t) := by
  exact (measurableSet_le (f := fun v : ℝ × ℝ => v.1) (g := fun v => t * (v.1 + v.2))
    (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun v : ℝ × ℝ => v.1 + v.2) (g := fun _ => 1) (by fun_prop) (by fun_prop))

lemma mS (t : ℝ) : MeasurableSet (S t) := by
  have hm : Measurable (Complex.normSq : ℂ → ℝ) := Complex.continuous_normSq.measurable
  exact (measurableSet_le (f := fun v : ℂ × ℂ => Complex.normSq v.1)
    (g := fun v => t * (Complex.normSq v.1 + Complex.normSq v.2)) (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (f := fun v : ℂ × ℂ => Complex.normSq v.1 + Complex.normSq v.2)
      (g := fun _ => 1) (by fun_prop) (by fun_prop))

lemma area (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) (T t) = ENNReal.ofReal (t/2) := by
  rw [Measure.prod_restrict, Measure.restrict_apply (mT t)]
  rcases h0.eq_or_lt with rfl | h0
  · have : T 0 ∩ Ici (0:ℝ) ×ˢ Ici (0:ℝ) ⊆ {0} ×ˢ univ := by
      rintro ⟨x, y⟩ ⟨⟨h, _⟩, hx, _⟩
      simp only [zero_mul, mem_Ici] at h hx
      exact ⟨le_antisymm h hx, mem_univ _⟩
    simpa using measure_mono_null this (by rw [Measure.prod_prod]; simp)
  rw [Measure.prod_apply ((mT t).inter (measurableSet_Ici.prod measurableSet_Ici))]
  have hs : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' (T t ∩ Ici (0:ℝ) ×ˢ Ici (0:ℝ))) =
      (Icc 0 t).indicator (fun x => ENNReal.ofReal (1 - x * (1/t))) x := by
    intro x
    by_cases hx : x ∈ Icc 0 t
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' (T t ∩ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) = Icc (x*(1-t)/t) (1-x) := by
        ext y
        simp only [T, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ici, mem_Icc]
        rw [div_le_iff₀ h0]
        have h2 : 0 ≤ x*(1-t) := mul_nonneg hx.1 (by linarith)
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> nlinarith
        · rintro ⟨a, b⟩
          have : 0 ≤ y := by
            by_contra h; push Not at h; nlinarith
          exact ⟨⟨by nlinarith, by linarith⟩, hx.1, this⟩
      rw [this, Real.volume_Icc]; congr 1; field_simp; ring
    · rw [indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext y
      simp only [T, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨a, b⟩, c, d⟩
      exact hx ⟨c, by nlinarith⟩
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0.le,
      intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_mul_const]
    simp
    field_simp; ring
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [Pi.zero_apply]
    have : x * (1/t) ≤ 1 := by rw [mul_one_div, div_le_one h0]; exact hx.2
    linarith

lemma volS (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (volume : Measure (ℂ × ℂ)) (S t) = ENNReal.ofReal (Real.pi^2/2) * ENNReal.ofReal t := by
  have hm : Measurable (Complex.normSq : ℂ → ℝ) := Complex.continuous_normSq.measurable
  have : S t = Prod.map Complex.normSq Complex.normSq ⁻¹' T t := rfl
  rw [this, ← Measure.map_apply (hm.prodMap hm) (mT t), Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ hm hm, map_normSq, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.smul_apply, Measure.smul_apply, area t h0 h1, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

abbrev G : Type := Matrix.unitaryGroup (Fin 2) ℂ

/-- row vector times matrix -/
def act (U : Matrix (Fin 2) (Fin 2) ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) where
  toFun v := (v.1 * U 0 0 + v.2 * U 1 0, v.1 * U 0 1 + v.2 * U 1 1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

lemma act_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) : act V (act U v) = act (U * V) v := by
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp <;> ring

lemma act_one (v : ℂ × ℂ) : act 1 v = v := by simp [act]

lemma rows (U : G) : (U:Matrix (Fin 2) (Fin 2) ℂ) * star (U:Matrix (Fin 2) (Fin 2) ℂ) = 1 := U.2.2

lemma cols (U : G) : star (U:Matrix (Fin 2) (Fin 2) ℂ) * (U:Matrix (Fin 2) (Fin 2) ℂ) = 1 := U.2.1

lemma normSq_act (U : G) (v : ℂ × ℂ) : Complex.normSq (act U v).1 + Complex.normSq (act U v).2 =
    Complex.normSq v.1 + Complex.normSq v.2 := by
  have h := rows U
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply, Fin.isValue] at h00 h01 h10 h11
  simp at h00 h01 h10 h11
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, act, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul]
  linear_combination (starRingEnd ℂ v.1 * v.1) * h00 + (starRingEnd ℂ v.2 * v.2) * h11 +
    (starRingEnd ℂ v.2 * v.1) * h01 + (starRingEnd ℂ v.1 * v.2) * h10

lemma map_act (U : G) : (volume : Measure (ℂ × ℂ)).map (act U) = volume := by
  have hd : LinearMap.det (act U) ≠ 0 := by
    have : LinearMap.det (act (star (U:Matrix (Fin 2) (Fin 2) ℂ))) * LinearMap.det (act U) = 1 := by
      rw [← LinearMap.det_comp]
      have : (act (star (U:Matrix (Fin 2) (Fin 2) ℂ))) ∘ₗ (act U) = LinearMap.id := by
        apply LinearMap.ext
        intro v
        rw [LinearMap.comp_apply, act_mul, rows, act_one, LinearMap.id_apply]
      rw [this, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one this
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℂ × ℂ)) hd
  have hc : Measurable (act U) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hB : act U ⁻¹' S 1 = S 1 := by
    ext v
    have := normSq_act U v
    simp only [S, mem_preimage, mem_ofPred_eq, this, one_mul]
    have a1 := Complex.normSq_nonneg (act U v).2
    have a2 := Complex.normSq_nonneg v.2
    constructor <;> rintro ⟨_, b⟩ <;> exact ⟨by linarith, b⟩
  have h2 := congrArg (fun m => m (S 1)) h
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [Measure.map_apply hc (mS 1), hB] at h2
  have hv := volS 1 zero_le_one le_rfl
  have hv0 : (volume : Measure (ℂ × ℂ)) (S 1) ≠ 0 := by
    rw [hv]; simp; positivity
  have hv1 : (volume : Measure (ℂ × ℂ)) (S 1) ≠ ⊤ := by
    rw [hv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : ENNReal.ofReal |(LinearMap.det (act U))⁻¹| = 1 :=
    ((ENNReal.mul_eq_right hv0 hv1).1 h2.symm)
  rw [h, this, one_smul]


lemma entry_meas [MeasurableSpace G] [BorelSpace G] (i j : Fin 2) :
    Measurable (fun U : G => (U : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  apply Continuous.measurable
  exact (continuous_subtype_val).matrix_elem i j

/-- a unitary matrix with prescribed second row -/
lemma exists_row (w : ℂ × ℂ) (h : Complex.normSq w.1 + Complex.normSq w.2 = 1) :
    ∃ g : G, (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = w.1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = w.2 := by
  refine ⟨⟨!![star w.2, - star w.1; w.1, w.2], ?_⟩, by simp, by simp⟩
  rw [Matrix.mem_unitaryGroup_iff]
  have h' : (starRingEnd ℂ w.1 * w.1) + (starRingEnd ℂ w.2 * w.2) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]; exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h'
  · ring
  · ring
  · linear_combination h'

lemma slice [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] (t : ℝ)
    (v : ℂ × ℂ) (hv : 0 < Complex.normSq v.1 + Complex.normSq v.2) :
    μ {U : G | Complex.normSq (act U v).1 ≤ t * (Complex.normSq v.1 + Complex.normSq v.2)} =
    μ {U : G | Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ≤ t} := by
  set r := Complex.normSq v.1 + Complex.normSq v.2 with hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hv
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hv.le
  obtain ⟨g, g0, g1⟩ := exists_row (v.1 / (Real.sqrt r : ℂ), v.2 / (Real.sqrt r : ℂ)) (by
    simp only [map_div₀, Complex.normSq_ofReal, hsq]
    rw [← add_div, ← hr, div_self hv.ne'])
  rw [← measure_preimage_mul μ g {U : G | Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ≤ t}]
  congr 1
  ext U
  have e : (act U v).1 = (Real.sqrt r : ℂ) * ((g * U : G) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
    have : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, g0, g1]
    field_simp
  simp only [mem_ofPred_eq, mem_preimage]
  rw [e, Complex.normSq_mul, Complex.normSq_ofReal, hsq, mul_comm t]
  exact mul_le_mul_iff_right₀ hv

lemma act_meas [MeasurableSpace G] [BorelSpace G] :
    Measurable (fun p : G × (ℂ × ℂ) => act p.1 p.2) := by
  have h : ∀ i j, Measurable (fun p : G × (ℂ × ℂ) => (p.1 : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
    fun i j => (entry_meas i j).comp measurable_fst
  have h1 : Measurable (fun p : G × (ℂ × ℂ) => p.2.1) := measurable_fst.comp measurable_snd
  have h2 : Measurable (fun p : G × (ℂ × ℂ) => p.2.2) := measurable_snd.comp measurable_snd
  exact ((h1.mul (h 0 0)).add (h2.mul (h 1 0))).prodMk ((h1.mul (h 0 1)).add (h2.mul (h 1 1)))

lemma law [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure μ] (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    μ {U : G | Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ≤ t} = ENNReal.ofReal t := by
  set c := μ {U : G | Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ≤ t} with hc
  have hA := act_meas
  have hE := hA (mS t)
  have e1 : (μ.prod (volume : Measure (ℂ × ℂ))) ((fun p : G × (ℂ × ℂ) => act p.1 p.2) ⁻¹' S t) =
      volume (S t) := by
    rw [Measure.prod_apply hE]
    have : ∀ U : G, (volume : Measure (ℂ × ℂ)) (Prod.mk U ⁻¹' ((fun p : G × (ℂ × ℂ) => act p.1 p.2) ⁻¹' S t))
        = volume (S t) := by
      intro U
      have hm : Measurable (act U) := (LinearMap.continuous_of_finiteDimensional _).measurable
      conv_rhs => rw [← map_act U, Measure.map_apply hm (mS t)]
      rfl
    simp [this]
  have e2 : (μ.prod (volume : Measure (ℂ × ℂ))) ((fun p : G × (ℂ × ℂ) => act p.1 p.2) ⁻¹' S t) =
      c * volume (S 1) := by
    rw [Measure.prod_apply_symm hE, ← lintegral_indicator_const (mS 1)]
    apply lintegral_congr_ae
    have hne : ∀ᵐ v : ℂ × ℂ, v ≠ 0 := by
      have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
        inferInstanceAs (((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure)
      exact Measure.ae_ne volume 0
    filter_upwards [hne] with v hv
    have hv' : 0 < Complex.normSq v.1 + Complex.normSq v.2 := by
      have a1 := Complex.normSq_nonneg v.1
      have a2 := Complex.normSq_nonneg v.2
      rcases (add_nonneg a1 a2).eq_or_lt with h | h
      · exact absurd (Prod.ext (Complex.normSq_eq_zero.1 (by linarith)) (Complex.normSq_eq_zero.1 (by linarith))) hv
      · exact h
    by_cases hv1 : Complex.normSq v.1 + Complex.normSq v.2 ≤ 1
    · rw [indicator_of_mem (by exact ⟨by linarith [Complex.normSq_nonneg v.2], hv1⟩), hc, ← slice μ t v hv']
      congr 1
      ext U
      simp only [S, mem_preimage, mem_ofPred_eq, normSq_act, hv1, and_true]
    · rw [indicator_of_notMem (fun h => hv1 h.2)]
      convert measure_empty (μ := μ)
      ext U
      simp only [S, mem_preimage, mem_ofPred_eq, normSq_act, hv1, and_false, mem_empty_iff_false]
  rw [e1, volS t h0 h1, volS 1 zero_le_one le_rfl, ENNReal.ofReal_one, mul_one, mul_comm c] at e2
  exact ((ENNReal.mul_right_inj (by simp; positivity) ENNReal.ofReal_ne_top).1 e2).symm

lemma sin_int (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ Real.pi / 2) :
    ∫⁻ x in Icc 0 b, ENNReal.ofReal (Real.sin (2 * x)) = ENNReal.ofReal (Real.sin b ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.sin x ^ 2)]
    · simp
    · intro x _
      have h := (Real.hasDerivAt_sin x).pow 2
      have e : Real.sin (2 * x) = ((2:ℕ):ℝ) * Real.sin x ^ (2-1) * Real.cos x := by
        rw [Real.sin_two_mul]; simp
      rw [e]; exact h
    · apply Continuous.intervalIntegrable; fun_prop
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])


lemma param_eq (a b c d : ℝ) : param a b c d =
    !![(Real.cos a : ℂ) * Complex.exp (Complex.I * c), -(Real.sin a : ℂ) * Complex.exp (Complex.I * d);
      (Real.sin a : ℂ) * Complex.exp (Complex.I * (b + c)), (Real.cos a : ℂ) * Complex.exp (Complex.I * (b + d))] := by
  unfold param
  rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma norm_e (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

lemma angle_cos (U : G) (a : ℝ) (h : IsAngle U a) : ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ = Real.cos a := by
  obtain ⟨⟨h0, h1⟩, b, c, d, h⟩ := h
  rw [h, param_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, norm_mul, norm_e, mul_one, Complex.norm_real]
  exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩)

lemma angle_sin (U : G) (a : ℝ) (h : IsAngle U a) : ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ = Real.sin a := by
  obtain ⟨⟨h0, h1⟩, b, c, d, h⟩ := h
  rw [h, param_eq]
  have := norm_e (b + c)
  push_cast at this
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, this, mul_one, Complex.norm_real]
  exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))

lemma angle_eq (U : G) (a : ℝ) (h : IsAngle U a) :
    a = Real.arccos ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ := by
  rw [angle_cos U a h, Real.arccos_cos h.1.1 (by linarith [h.1.2, Real.pi_pos])]

lemma polar (z : ℂ) : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℝ)) := by
  rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

lemma exists_angle (U : G) : ∃ a, IsAngle U a := by
  have h := cols U
  have h' := rows U
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have r00 := congrFun (congrFun h' 0) 0
  have r11 := congrFun (congrFun h' 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply, Fin.isValue] at h00 h01 r00 r11
  simp only [if_true, RCLike.star_def, mul_comm _ (starRingEnd ℂ _), Complex.conj_mul'] at h00 r00 r11
  simp at h01
  norm_cast at h00 r00 r11
  set M := (U : Matrix (Fin 2) (Fin 2) ℂ) with hM
  have n00 := norm_nonneg (M 0 0)
  have n10 := norm_nonneg (M 1 0)
  have n01 := norm_nonneg (M 0 1)
  have n11 := norm_nonneg (M 1 1)
  have e01 : ‖M 0 1‖ = ‖M 1 0‖ := (sq_eq_sq₀ n01 n10).1 (by linarith)
  have e11 : ‖M 1 1‖ = ‖M 0 0‖ := (sq_eq_sq₀ n11 n00).1 (by linarith)
  have hc : Real.cos (Real.arccos ‖M 0 0‖) = ‖M 0 0‖ := Real.cos_arccos (by linarith) (by nlinarith)
  have hs : Real.sin (Real.arccos ‖M 0 0‖) = ‖M 1 0‖ := by
    rw [Real.sin_arccos, ← h00, add_sub_cancel_left, Real.sqrt_sq n10]
  refine ⟨Real.arccos ‖M 0 0‖, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 n00⟩, ?_⟩
  rcases eq_or_ne (M 1 0) 0 with hz | hz
  · refine ⟨(M 1 1).arg, (M 0 0).arg, 0, ?_⟩
    have hz1 : M 0 1 = 0 := by rw [← norm_eq_zero, e01, hz, norm_zero]
    rw [param_eq, hc, hs, ← hM]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using polar (M 0 0)
    · simp [hz, hz1]
    · simp [hz]
    · simpa [e11] using polar (M 1 1)
  · refine ⟨(M 1 0).arg - (M 0 0).arg, (M 0 0).arg, (- M 0 1).arg, ?_⟩
    have p0 := polar (M 0 0)
    have p1 := polar (M 1 0)
    have p2 := polar (- M 0 1)
    generalize (- M 0 1).arg = d at p2 ⊢
    rw [norm_neg, e01] at p2
    rw [param_eq, hc, hs, ← hM]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using p0
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul]
      rw [← p2, neg_neg]
    · simpa using p1
    · have hz' : starRingEnd ℂ (M 1 0) ≠ 0 := by simpa using hz
      have hn : (‖M 1 0‖ : ℂ) ≠ 0 := by simpa using hz
      simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_sub]
      apply mul_left_cancel₀ hz'
      have : starRingEnd ℂ (M 1 0) * M 1 1 = starRingEnd ℂ (M 0 0) * (- M 0 1) := by
        linear_combination h01
      rw [this, p2]
      conv_lhs => rw [p0]
      conv_rhs => lhs; rw [p1]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have x1 : Complex.exp (Complex.I * (((M 1 0).arg : ℂ) - ((M 0 0).arg : ℂ) + (d : ℂ))) =
        Complex.exp (Complex.I * ((M 1 0).arg : ℂ)) * Complex.exp (-Complex.I * ((M 0 0).arg : ℂ)) *
          Complex.exp (Complex.I * (d : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have x2 : Complex.exp (-Complex.I * ((M 1 0).arg : ℂ)) * Complex.exp (Complex.I * ((M 1 0).arg : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [x1]
      linear_combination (-(‖M 0 0‖ : ℂ) * ‖M 1 0‖ * Complex.exp (-Complex.I * ((M 0 0).arg : ℂ)) *
          Complex.exp (Complex.I * (d : ℂ))) * x2

end OMA.P_mo_188049_c2

open OMA.P_mo_188049_c2 OMA.S_mo_188049_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_188049_c2.main := by
  refine ⟨fun U => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_angle U
    exact ⟨a, ha, fun b hb => (angle_eq U b hb).trans (angle_eq U a ha).symm⟩
  intro _ _ Ω _ P _ U α hU hH hα
  have : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  have hm : Measurable α := by
    have : α = fun ω => Real.arccos ‖(U ω : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ :=
      funext fun ω => angle_eq _ _ (hα ω)
    rw [this]
    exact Real.continuous_arccos.measurable.comp ((entry_meas 0 0).comp hU).norm
  have : IsProbabilityMeasure (P.map α) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rcases lt_or_ge x 0 with hx | hx
  · have e1 : α ⁻¹' Iic x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      linarith [(hα ω).1.1]
    have e2 : Iic x ∩ Icc 0 (Real.pi / 2) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [e1, e2]; simp
  · have hb0 : 0 ≤ min x (Real.pi / 2) := le_min hx (by positivity)
    have hb1 := min_le_right x (Real.pi / 2)
    have e2 : Iic x ∩ Icc 0 (Real.pi / 2) = Icc 0 (min x (Real.pi / 2)) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
    rw [e2, sin_int _ hb0 hb1]
    set b := min x (Real.pi / 2) with hb
    have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
    have hl := law (P.map U) (Real.sin b ^ 2) (by positivity) (Real.sin_sq_le_one b)
    have hms : MeasurableSet {V : G | Complex.normSq ((V : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ≤ Real.sin b ^ 2} :=
      measurableSet_le (Complex.continuous_normSq.measurable.comp (entry_meas 1 0)) measurable_const
    rw [← hl, Measure.map_apply hU hms]
    congr 1
    ext ω
    have hω := (hα ω).1
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    rw [Complex.normSq_eq_norm_sq, angle_sin _ _ (hα ω),
      sq_le_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hω.1 (by linarith [hω.2, Real.pi_pos])) hsb,
      Real.strictMonoOn_sin.le_iff_le ⟨by linarith [hω.1, Real.pi_pos], hω.2⟩ ⟨by linarith [Real.pi_pos], hb1⟩,
      hb, le_min_iff]
    exact ⟨fun h => ⟨h, hω.2⟩, fun h => h.1⟩
