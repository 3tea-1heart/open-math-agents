import OMAStatements.S_mo_193429_c2

namespace OMA.P_mo_193429_c2

open MeasureTheory ProbabilityTheory Filter Topology

lemma cf_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hb : ∀ ω, X ω ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : |t| ≤ 1) :
    ‖charFun (P.map X) t‖ ^ 2 ≤
      1 - 4 / Real.pi ^ 2 * t ^ 2 * (∫ ω, X ω ^ 2 ∂P - (∫ ω, X ω ∂P) ^ 2) := by
  have ib : ∀ f : ℝ → ℝ, Continuous f → Integrable (fun ω => f (X ω)) P := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.of_bound (hf.measurable.comp hX).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC _ (hb ω))
  set C := ∫ ω, Real.cos (t * X ω) ∂P with hC
  set S := ∫ ω, Real.sin (t * X ω) ∂P with hS
  set m1 := ∫ ω, X ω ∂P with hm1
  set m2 := ∫ ω, X ω ^ 2 ∂P with hm2
  have ic : Integrable (fun ω => Real.cos (t * X ω)) P := ib (fun x => Real.cos (t * x)) (by fun_prop)
  have is : Integrable (fun ω => Real.sin (t * X ω)) P := ib (fun x => Real.sin (t * x)) (by fun_prop)
  have i1 : Integrable (fun ω => X ω) P := ib (fun x => x) (by fun_prop)
  have i2 : Integrable (fun ω => X ω ^ 2) P := ib (fun x => x ^ 2) (by fun_prop)
  have hcf : charFun (P.map X) t = (C : ℂ) + S * Complex.I := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop), hC, hS,
      ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add ic.ofReal (is.ofReal.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [Complex.exp_mul_I]
    push_cast
    rfl
  have hn : ‖charFun (P.map X) t‖ ^ 2 = C * C + S * S := by
    rw [hcf, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    ring
  set a := 2 / Real.pi ^ 2 * t ^ 2 with ha
  have key : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      C * Real.cos (t * y) + S * Real.sin (t * y) ≤ 1 - a * (m2 - 2 * y * m1 + y ^ 2) := by
    intro y hy
    have e1 : C * Real.cos (t * y) + S * Real.sin (t * y)
        = ∫ ω, (Real.cos (t * X ω) * Real.cos (t * y) + Real.sin (t * X ω) * Real.sin (t * y)) ∂P := by
      rw [integral_add (ic.mul_const _) (is.mul_const _), integral_mul_const, integral_mul_const]
    have e2 : 1 - a * (m2 - 2 * y * m1 + y ^ 2)
        = ∫ ω, (1 - a * (X ω ^ 2 - 2 * y * X ω + y ^ 2)) ∂P := by
      have k1 : Integrable (fun ω => X ω ^ 2 - 2 * y * X ω) P := i2.sub (i1.const_mul _)
      have k2 : Integrable (fun ω => a * (X ω ^ 2 - 2 * y * X ω + y ^ 2)) P :=
        (k1.add (integrable_const _)).const_mul _
      rw [integral_sub (integrable_const _) k2, integral_const_mul,
        integral_add k1 (integrable_const _),
        integral_sub i2 (i1.const_mul _), integral_const_mul]
      simp [← hm1, ← hm2]
    rw [e1, e2]
    refine integral_mono ((ic.mul_const _).add (is.mul_const _))
      ((integrable_const _).sub
        (((i2.sub (i1.const_mul _)).add (integrable_const _)).const_mul _)) fun ω => ?_
    have hx := hb ω
    have h1 : |t * X ω - t * y| ≤ Real.pi := by
      rw [← mul_sub, abs_mul]
      have : |X ω - y| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have := Real.pi_gt_three
      nlinarith [abs_nonneg t, abs_nonneg (X ω - y)]
    have h2 := Real.cos_le_one_sub_mul_cos_sq h1
    rw [Real.cos_sub] at h2
    simp only
    calc _ ≤ _ := h2
      _ = _ := by rw [ha]; ring
  have e3 : C * C + S * S = ∫ ω, (C * Real.cos (t * X ω) + S * Real.sin (t * X ω)) ∂P := by
    rw [integral_add (ic.const_mul _) (is.const_mul _), integral_const_mul, integral_const_mul]
  have e4 : ∫ ω, (1 - a * (m2 - 2 * X ω * m1 + X ω ^ 2)) ∂P = 1 - a * (m2 - 2 * m1 * m1 + m2) := by
    have j : Integrable (fun ω => 2 * X ω * m1) P := (i1.const_mul 2).mul_const m1
    have k1 : Integrable (fun ω => m2 - 2 * X ω * m1) P := (integrable_const _).sub j
    have k2 : Integrable (fun ω => a * (m2 - 2 * X ω * m1 + X ω ^ 2)) P :=
      (k1.add i2).const_mul _
    rw [integral_sub (integrable_const _) k2, integral_const_mul,
      integral_add k1 i2,
      integral_sub (integrable_const _) j, integral_mul_const, integral_const_mul]
    simp [← hm1, ← hm2]
  have e5 : C * C + S * S ≤ 1 - a * (m2 - 2 * m1 * m1 + m2) := by
    rw [e3, ← e4]
    have j : Integrable (fun ω => 2 * X ω * m1) P := (i1.const_mul 2).mul_const m1
    exact integral_mono ((ic.const_mul _).add (is.const_mul _))
      ((integrable_const _).sub ((((integrable_const _).sub j).add i2).const_mul _))
      fun ω => key _ (hb ω)
  rw [hn]
  calc _ ≤ _ := e5
    _ = _ := by rw [ha]; ring

/-- The projection of the line onto `[-1, 1]`. -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clip_cont : Continuous clip := by unfold clip; fun_prop

lemma clip_abs (x : ℝ) : |clip x| ≤ 1 := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : clip x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Convergence in distribution gives convergence of integrals of bounded continuous functions. -/
lemma tid_int {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] (X : ℕ → Ω → ℝ)
    (Y : Ω' → ℝ) (h : TendstoInDistribution X atTop Y (fun _ => P) P')
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ ω, f (Y ω) ∂P')) := by
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
  have e : ∀ n, ∫ x, f x ∂(P.map (X n)) = ∫ ω, f (X n ω) ∂P := fun n =>
    integral_map (h.forall_aemeasurable n) hf.aestronglyMeasurable
  have e' : ∫ x, f x ∂(P'.map Y) = ∫ ω, f (Y ω) ∂P' :=
    integral_map h.aemeasurable_limit hf.aestronglyMeasurable
  rw [← e']
  simp_rw [← e]
  exact h1

/-- The variances have a positive lower bound from some index on. -/
lemma var_low {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] (X : ℕ → Ω → ℝ)
    (hb : ∀ n ω, X n ω ∈ Set.Icc (-1 : ℝ) 1)
    (Y : Ω' → ℝ) (h : TendstoInDistribution X atTop Y (fun _ => P) P')
    (hY : ∀ c : ℝ, P'.map Y ≠ Measure.dirac c) :
    ∃ v : ℝ, 0 < v ∧ ∃ K : ℕ, ∀ k ≥ K, v ≤ ∫ ω, X k ω ^ 2 ∂P - (∫ ω, X k ω ∂P) ^ 2 := by
  have hYm := h.aemeasurable_limit
  have t1 := tid_int P P' X Y h clip clip_cont 1 clip_abs
  have t2 := tid_int P P' X Y h (fun x => clip x ^ 2) (clip_cont.pow 2) 1 (fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (clip_abs x))
  have t3 := tid_int P P' X Y h (fun x => min 1 |x - clip x|)
    (by have := clip_cont; fun_prop) 1 (fun x => by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
  simp only [clip_eq (hb _ _), sub_self, abs_zero] at t1 t2 t3
  have hcm : AEStronglyMeasurable (fun ω => clip (Y ω)) P' :=
    (clip_cont.measurable.comp_aemeasurable hYm).aestronglyMeasurable
  have hmem : MemLp (fun ω => clip (Y ω)) 2 P' :=
    MemLp.of_bound hcm 1 (Eventually.of_forall fun ω => clip_abs _)
  have hvar := variance_eq_sub hmem
  have hpos : 0 < Var[fun ω => clip (Y ω); P'] := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
    have a1 := ae_eq_integral_of_variance_eq_zero hmem h0.symm
    have a2 : ∫ ω, min 1 |Y ω - clip (Y ω)| ∂P' = 0 := by
      refine tendsto_nhds_unique t3 ?_
      simp
    have a3 : (fun ω => min 1 |Y ω - clip (Y ω)|) =ᵐ[P'] 0 := by
      refine (integral_eq_zero_iff_of_nonneg
        (fun ω => le_min zero_le_one (abs_nonneg _)) ?_).1 a2
      refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
      · have : Continuous fun x : ℝ => min 1 |x - clip x| := by have := clip_cont; fun_prop
        exact (this.measurable.comp_aemeasurable hYm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _
    apply hY (∫ ω, clip (Y ω) ∂P')
    have a4 : Y =ᵐ[P'] fun _ => ∫ ω, clip (Y ω) ∂P' := by
      filter_upwards [a1, a3] with ω h1 h2
      have h2' : min 1 |Y ω - clip (Y ω)| = 0 := h2
      have h3 : |Y ω - clip (Y ω)| = 0 := by
        rcases min_choice 1 |Y ω - clip (Y ω)| with h | h
        · rw [h] at h2'; norm_num at h2'
        · rw [← h, h2']
      rw [← h1]
      linarith [abs_eq_zero.1 h3]
    rw [Measure.map_congr a4, Measure.map_const]
    simp
  refine ⟨Var[fun ω => clip (Y ω); P'] / 2, by linarith, ?_⟩
  have t4 := t2.sub (t1.pow 2)
  have e : ∫ ω, clip (Y ω) ^ 2 ∂P' - (∫ ω, clip (Y ω) ∂P') ^ 2 = Var[fun ω => clip (Y ω); P'] :=
    hvar.symm
  rw [e] at t4
  obtain ⟨K, hK⟩ := eventually_atTop.1 (t4.eventually_const_le (half_lt_self hpos))
  exact ⟨K, hK⟩

lemma prod_bound (f : ℕ → ℝ) (K : ℕ) (e : ℝ) (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1)
    (h2 : ∀ k ≥ K, f k ≤ e) (m : ℕ) : ∏ k ∈ Finset.range (K + m), f k ≤ e ^ m := by
  induction m with
  | zero => simpa using Finset.prod_le_one (fun k _ => h0 k) (fun k _ => h1 k)
  | succ m ih =>
    rw [← add_assoc, Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (h2 _ (by omega)) (h0 _)
      (pow_nonneg ((h0 K).trans (h2 K le_rfl)) _)

end OMA.P_mo_193429_c2

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_193429_c2 OMA.P_mo_193429_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_193429_c2.main := by
  intro Ω _ P _ X hX hind hb _ ⟨Ω₁, _, P₁, _, Y, hY, hYnd⟩ p hp ⟨Ω₂, _, P₂, _, Z, hZ⟩
  obtain ⟨v, hv, K, hK⟩ := var_low P P₁ X hb Y hY hYnd
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℝ, 1 / 2 < q ∧ q < min p 1 :=
    exists_between (lt_min hp (by norm_num))
  have hqp : q < p := hq2.trans_le (min_le_left _ _)
  have hq3 : q < 1 := hq2.trans_le (min_le_right _ _)
  -- with the smaller exponent `q` the limit is `0`
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ (q - p)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := p - q) (by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hslut := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.1 * x.2) (by fun_prop)
    (Y := fun (n : ℕ) _ => (n : ℝ) ^ (q - p)) (c := 0)
    (tendstoInMeasure_of_tendsto_ae (fun n => by fun_prop) (Eventually.of_forall fun _ => hs))
    (fun n => by fun_prop)
  have hcf := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hslut.tendsto 1
  simp only [ProbabilityMeasure.coe_mk, mul_zero, Measure.map_const, measure_univ, one_smul] at hcf
  rw [charFun_dirac] at hcf
  have hcf2 := (hcf.norm).pow 2
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one,
    one_pow] at hcf2
  set c := 4 / Real.pi ^ 2 * v with hc
  have hcpos : 0 < c := by positivity
  have hzero : Tendsto (fun n : ℕ => Real.exp (-(c * ((n : ℝ) ^ (2 * q - 1) - K)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hcpos ?_)
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  have hle : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hcf2 hzero ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    set t := (n : ℝ) ^ (q - 1) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hfun : (fun ω => (n : ℝ) ^ p * avg X n ω * (n : ℝ) ^ (q - p))
        = fun ω => t * ∑ i ∈ Finset.range n, X i ω := by
      funext ω
      have : (n : ℝ) ^ p * (n : ℝ) ^ (q - p) = t * n := by
        rw [ht, ← Real.rpow_add hn0, ← Real.rpow_add_one hn0.ne']
        congr 1; ring
      unfold avg
      calc _ = (n : ℝ) ^ p * (n : ℝ) ^ (q - p) * ((∑ i ∈ Finset.range n, X i ω) / n) := by ring
        _ = _ := by rw [this]; field_simp
    rw [hfun, charFun_map_mul_comp (by fun_prop), mul_one,
      iIndepFun.charFun_map_fun_finsetSum_eq_prod (fun i _ => (hX i).aemeasurable)
        (hind.restrict _), Finset.prod_apply, norm_prod, ← Finset.prod_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
    have hbd := prod_bound (fun k => ‖charFun (P.map (X k)) t‖ ^ 2) K (Real.exp (-(c * t ^ 2)))
      (fun k => by positivity)
      (fun k => by
        have := Measure.isProbabilityMeasure_map (μ := P) (hX k).aemeasurable
        exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
      (fun k hk => by
        refine (cf_bound P (X k) (hX k) (hb k) t (by rwa [abs_of_nonneg ht0])).trans ?_
        have h1 := Real.add_one_le_exp (-(c * t ^ 2))
        have h2 : c * t ^ 2 ≤ 4 / Real.pi ^ 2 * t ^ 2 *
            (∫ ω, X k ω ^ 2 ∂P - (∫ ω, X k ω ∂P) ^ 2) := by
          rw [hc]
          calc _ = 4 / Real.pi ^ 2 * t ^ 2 * v := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hK k hk) (by positivity)
        linarith) m
    refine hbd.trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h3 : ((K + m : ℕ) : ℝ) ^ (2 * q - 1) = t ^ 2 * ((K + m : ℕ) : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add_one hn0.ne']
      congr 1; push_cast; ring
    rw [h3]
    have h4 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    push_cast
    have h5 : 0 ≤ c * ((K : ℝ) * (1 - t ^ 2)) := by
      have : 0 ≤ 1 - t ^ 2 := by linarith
      positivity
    nlinarith [h5]
  exact absurd hle (by norm_num)
