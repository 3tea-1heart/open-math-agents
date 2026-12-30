import OMAStatements.S_mo_243567_c2

namespace OMA.P_mo_243567_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

/-- The fourth moment of the standard Gaussian. -/
noncomputable def C4 : ℝ := ∫ z, z ^ 4 ∂(gaussianReal 0 1)

lemma C4_nonneg : 0 ≤ C4 := integral_nonneg fun z => by positivity

lemma map_std (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun z => Real.sqrt v * z) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp

lemma int_pow (v : ℝ≥0) (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)).integrable_norm_pow (by omega)
    refine (integrable_norm_iff (by fun_prop)).1 ?_
    simpa using h

lemma sq_moment (v : ℝ≥0) : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  exact h

lemma fourth_moment (v : ℝ≥0) : ∫ z, z ^ 4 ∂(gaussianReal 0 v) = C4 * v ^ 2 := by
  rw [map_std, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, mul_comm, C4]
  congr 1
  have : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt v.2
  calc (Real.sqrt v) ^ 4 = ((Real.sqrt v) ^ 2) ^ 2 := by ring
    _ = _ := by rw [this]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma int_X {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0} (h : μ.map X = gaussianReal 0 v) (n : ℕ) :
    Integrable (fun x => X x ^ n) μ := by
  have := int_pow v n
  rw [← h] at this
  exact this.comp_measurable hX

lemma mom_X {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0} (h : μ.map X = gaussianReal 0 v) (n : ℕ) :
    ∫ x, X x ^ n ∂μ = ∫ z, z ^ n ∂(gaussianReal 0 v) := by
  rw [← h, integral_map hX.aemeasurable (by fun_prop)]

/-- On an event of small probability the second moment is at most half the variance. -/
lemma small_event {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0} (h : μ.map X = gaussianReal 0 v)
    {A : Set Ω} (hA : MeasurableSet A) (hs : μ.real A ≤ 1 / (4 * (C4 + 1))) :
    ∫ x in A, X x ^ 2 ∂μ ≤ v / 2 := by
  have hC := C4_nonneg
  have h2 := int_X hX h 2
  have h4 := int_X hX h 4
  rcases eq_or_ne v 0 with rfl | hv
  · calc ∫ x in A, X x ^ 2 ∂μ ≤ ∫ x, X x ^ 2 ∂μ :=
        setIntegral_le_integral h2 (ae_of_all _ fun x => by positivity)
      _ = ((0 : ℝ≥0) : ℝ) := by rw [mom_X hX h 2, sq_moment]
      _ ≤ _ := by simp
  · have hv' : (0 : ℝ) < v := by positivity
    set D : ℝ := C4 + 1 with hD
    have hDpos : 0 < D := by positivity
    have key : ∀ x, X x ^ 2 ≤ (1 / (4 * D * v)) * X x ^ 4 + D * v := by
      intro x
      have h1 : 0 ≤ (1 / (4 * D * v)) * (X x ^ 2 - 2 * D * v) ^ 2 := by positivity
      have h3 : (1 / (4 * D * v)) * (X x ^ 2 - 2 * D * v) ^ 2
          = (1 / (4 * D * v)) * X x ^ 4 + D * v - X x ^ 2 := by
        field_simp
        ring
      linarith
    calc ∫ x in A, X x ^ 2 ∂μ
        ≤ ∫ x in A, ((1 / (4 * D * v)) * X x ^ 4 + D * v) ∂μ :=
          integral_mono h2.integrableOn
            (Integrable.add (h4.const_mul (1 / (4 * D * v))).integrableOn
              (integrable_const (D * (v : ℝ)))) key
      _ = (1 / (4 * D * v)) * ∫ x in A, X x ^ 4 ∂μ + μ.real A * (D * v) := by
          rw [integral_add (h4.const_mul _).integrableOn (integrable_const _),
            integral_const_mul, setIntegral_const, smul_eq_mul]
      _ ≤ (1 / (4 * D * v)) * (D * v ^ 2) + 1 / (4 * D) * (D * v) := by
          gcongr
          calc ∫ x in A, X x ^ 4 ∂μ ≤ ∫ x, X x ^ 4 ∂μ :=
                setIntegral_le_integral h4 (ae_of_all _ fun x => by positivity)
            _ = C4 * v ^ 2 := by rw [mom_X hX h 4, fourth_moment]
            _ ≤ D * v ^ 2 := by gcongr; linarith
      _ = v / 2 := by
          field_simp
          ring

/-- The criterion for a sequence of centered Gaussian variables with arbitrary dependence. -/
lemma criterion {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) {v : ℕ → ℝ≥0}
    (h : ∀ k, μ.map (X k) = gaussianReal 0 (v k)) :
    (∀ᵐ x ∂μ, Summable fun k => X k x ^ 2) ↔ Summable fun k => (v k : ℝ) := by
  constructor
  · intro hs
    -- events with bounded partial sums
    let B : ℕ → Set Ω := fun R => {x | ∀ n, ∑ k ∈ Finset.range n, X k x ^ 2 ≤ (R : ℝ)}
    have hBm : ∀ R, MeasurableSet (B R) := fun R => by
      have : B R = ⋂ n, {x | ∑ k ∈ Finset.range n, X k x ^ 2 ≤ (R : ℝ)} := by
        ext x; simp [B]
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_le
        (Finset.measurable_sum _ fun k _ => (hX k).pow_const 2) measurable_const
    have hmono : Monotone B := fun R R' hR x hx n =>
      (hx n).trans (by exact_mod_cast hR)
    have hU : μ (⋃ R, B R) = 1 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion hBm) |>.symm]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hs] with x hx
      simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion]
      obtain ⟨R, hR⟩ := exists_nat_ge (∑' k, X k x ^ 2)
      exact ⟨R, fun n => (hx.sum_le_tsum _ fun k _ => by positivity).trans hR⟩
    have hlim : Tendsto (fun R => μ.real (B R)) atTop (𝓝 1) := by
      have := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [hU] at this
      exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp this
    have hC := C4_nonneg
    have hpos : (0 : ℝ) < 1 / (4 * (C4 + 1)) := by positivity
    obtain ⟨R, hR⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self 1 hpos))).exists
    have hcompl : μ.real (B R)ᶜ ≤ 1 / (4 * (C4 + 1)) := by
      rw [probReal_compl_eq_one_sub (hBm R)]
      linarith
    refine summable_of_sum_range_le (c := 2 * R) (fun k => (v k).2) fun n => ?_
    have h2 := fun k => int_X (hX k) (h k) 2
    have e1 : ∑ k ∈ Finset.range n, (v k : ℝ)
        = ∑ k ∈ Finset.range n, (∫ x in B R, X k x ^ 2 ∂μ)
          + ∑ k ∈ Finset.range n, ∫ x in (B R)ᶜ, X k x ^ 2 ∂μ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_add_compl (hBm R) (h2 k), mom_X (hX k) (h k) 2, sq_moment]
    have e2 : ∑ k ∈ Finset.range n, (∫ x in B R, X k x ^ 2 ∂μ) ≤ R := by
      rw [← integral_finsetSum _ fun k _ => (h2 k).integrableOn]
      calc ∫ x in B R, ∑ k ∈ Finset.range n, X k x ^ 2 ∂μ
          ≤ ∫ x in B R, (R : ℝ) ∂μ :=
            setIntegral_mono_on (integrable_finsetSum _ fun k _ => (h2 k).integrableOn)
              (integrable_const _) (hBm R) fun x hx => hx n
        _ = μ.real (B R) * R := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * R := by gcongr; exact measureReal_le_one
        _ = R := one_mul _
    have e3 : ∑ k ∈ Finset.range n, ∫ x in (B R)ᶜ, X k x ^ 2 ∂μ
        ≤ (∑ k ∈ Finset.range n, (v k : ℝ)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun k _ => small_event (hX k) (h k) (hBm R).compl hcompl
    linarith
  · intro hv
    have h2 := fun k => int_X (hX k) (h k) 2
    have hl : ∀ k, ∫⁻ x, ENNReal.ofReal (X k x ^ 2) ∂μ = ENNReal.ofReal (v k) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (h2 k) (ae_of_all _ fun x => by positivity),
        mom_X (hX k) (h k) 2, sq_moment]
    have hfin : ∫⁻ x, ∑' k, ENNReal.ofReal (X k x ^ 2) ∂μ ≠ ∞ := by
      rw [lintegral_tsum fun k => ((hX k).pow_const 2).ennreal_ofReal.aemeasurable]
      simp_rw [hl]
      exact hv.tsum_ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun k =>
      ((hX k).pow_const 2).ennreal_ofReal) hfin] with x hx
    have := ENNReal.summable_toReal hx.ne
    refine this.congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]

lemma memlp_iff (y : ℕ → ℝ) : Memℓp y 2 ↔ Summable fun k => y k ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

lemma meas_l2 : MeasurableSet {y : ℕ → ℝ | Memℓp y 2} := by
  have : {y : ℕ → ℝ | Memℓp y 2}
      = ⋃ R : ℕ, ⋂ n : ℕ, {y | ∑ k ∈ Finset.range n, y k ^ 2 ≤ (R : ℝ)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, memlp_iff]
    constructor
    · intro hy
      obtain ⟨R, hR⟩ := exists_nat_ge (∑' k, y k ^ 2)
      exact ⟨R, fun n => (hy.sum_le_tsum _ fun k _ => by positivity).trans hR⟩
    · rintro ⟨R, hR⟩
      exact summable_of_sum_range_le (fun k => by positivity) hR
  rw [this]
  exact MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => measurableSet_le
    (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).pow_const 2) measurable_const

end OMA.P_mo_243567_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_243567_c2 OMA.P_mo_243567_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_243567_c2.main := by
  intro _ _ μ _ hμ Q
  have : IsProbabilityMeasure μ := inferInstance
  have hQ : Measurable Q := measurable_pi_iff.2 fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) k).comp Q).continuous.measurable
  let L : ℕ → (H →L[ℝ] ℝ) := fun k => (coord k).comp Q
  have hL : ∀ k x, L k x = Q x k := fun k x => rfl
  have hLm : ∀ k, Measurable (L k) := fun k => (L k).continuous.measurable
  have hmap : ∀ k, μ.map (L k) = gaussianReal 0 (Var[L k; μ]).toNNReal := fun k => by
    rw [IsGaussian.map_eq_gaussianReal (L k), hμ (L k)]
  have hc := criterion hLm hmap
  have hcov : ∀ k, imageCov μ Q (coord k) (coord k) = ((Var[L k; μ]).toNNReal : ℝ) := fun k => by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_of_integral_eq_zero (hLm k).aemeasurable (hμ (L k))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change L k x * L k x = L k x ^ 2
    ring
  simp_rw [hcov]
  rw [← hc, Measure.map_apply hQ meas_l2, ← mem_ae_iff_prob_eq_one (hQ meas_l2)]
  refine Filter.eventually_congr (ae_of_all _ fun x => ?_)
  exact memlp_iff (Q x)
