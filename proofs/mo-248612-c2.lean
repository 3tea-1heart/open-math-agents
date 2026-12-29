import OMAStatements.S_mo_248612_c2
namespace OMA.P_mo_248612_c2
open Complex Metric Set Filter Topology

/-- An entire function whose exponential has at most exponential growth is affine. -/
lemma linear_of_re_le {p : ℂ → ℂ} (hp : Differentiable ℂ p) (hp0 : p 0 = 0) {A c : ℝ}
    (hA : 0 < A) (hc : 0 ≤ c) (h : ∀ z, (p z).re ≤ A + c * ‖z‖) : ∃ b : ℂ, ∀ z, p z = b * z := by
  have h1 : ∀ z, ‖p z‖ ≤ 2 * (A + c) + 4 * c * ‖z‖ := by
    intro z
    have hz := norm_nonneg z
    have := Complex.borelCaratheodory_zero (f := p) (M := A + c * (2 * ‖z‖ + 1)) (R := 2 * ‖z‖ + 1)
      (z := z) (by positivity) hp.differentiableOn
      (by
        intro w hw
        have hw' : ‖w‖ < 2 * ‖z‖ + 1 := by simpa using hw
        have := h w
        show (p w).re ≤ _
        nlinarith) (by positivity) (by simp; linarith) hp0
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ c * ‖z‖ := by positivity
    have : 0 ≤ c * ‖z‖ * ‖z‖ := by positivity
    nlinarith
  have h2 : ∀ z, ‖deriv p z‖ ≤ 2 * (A + c) + 8 * c := by
    intro z
    have hz := norm_nonneg z
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := p) (c := z) (R := 1 + ‖z‖)
      (C := 2 * (A + c) + 4 * c * (1 + 2 * ‖z‖)) (by positivity) hp.diffContOnCl
      (by
        intro w hw
        refine (h1 w).trans ?_
        have : ‖w‖ ≤ 1 + 2 * ‖z‖ := by
          have h3 : ‖w - z‖ = 1 + ‖z‖ := by simpa [dist_eq_norm] using hw
          have := norm_add_le (w - z) z
          simp only [sub_add_cancel] at this
          linarith
        gcongr)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ c * ‖z‖ := by positivity
    have : 0 ≤ A * ‖z‖ := by positivity
    nlinarith
  have h3 : ∀ z, deriv p z = deriv p 0 := fun z =>
    Complex.liouville_theorem_aux hp.deriv
      ((isBounded_iff_forall_norm_le).2 ⟨_, by rintro _ ⟨z, rfl⟩; exact h2 z⟩) z 0
  refine ⟨deriv p 0, fun z => ?_⟩
  have h4 : ∀ z w, p z - deriv p 0 * z = p w - deriv p 0 * w := by
    apply is_const_of_deriv_eq_zero (f := fun z => p z - deriv p 0 * z) (by fun_prop)
    intro z
    have := ((hp z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv p 0))).deriv
    simp only [id] at this
    rw [show (fun z => p z - deriv p 0 * z) = p - fun y => deriv p 0 * y from rfl, this, h3 z]; simp
  have := h4 z 0
  simp only [hp0, mul_zero, sub_zero] at this
  linear_combination this

/-- A nowhere vanishing entire function of exponential growth is `a * exp (b z)`. -/
lemma exp_form {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hne : ∀ z, h z ≠ 0) {C c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, ‖h z‖ ≤ C * Real.exp (c * ‖z‖)) : ∃ b : ℂ, ∀ z, h z = h 0 * exp (b * z) := by
  obtain ⟨P, hP⟩ := (hh.deriv.div hh hne).isExactOn_univ
  have hP' : ∀ z, HasDerivAt P (deriv h z / h z) z := fun z => hP z (mem_univ z)
  let p : ℂ → ℂ := fun z => P z - P 0
  have hp : ∀ z, HasDerivAt p (deriv h z / h z) z := fun z => (hP' z).sub_const _
  have hp0 : p 0 = 0 := sub_self _
  have key : ∀ z, h z = h 0 * exp (p z) := by
    have h5 : ∀ z w, h z * exp (- p z) = h w * exp (- p w) := by
      apply is_const_of_deriv_eq_zero (f := fun z => h z * exp (- p z))
      · exact fun z => ((hh z).hasDerivAt.mul (hp z).neg.cexp).differentiableAt
      · intro z
        have := ((hh z).hasDerivAt.mul (hp z).neg.cexp).deriv
        refine this.trans ?_
        have := hne z
        simp only [Pi.neg_apply]
        field_simp
        ring
    intro z
    have := h5 z 0
    simp only [hp0, neg_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add]; simp
  have h00 : 0 < ‖h 0‖ := norm_pos_iff.2 (hne 0)
  have hC : 0 < C := by
    have := hb 0
    simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at this
    linarith
  obtain ⟨b, hb'⟩ := linear_of_re_le (p := p) (fun z => (hp z).differentiableAt) hp0
    (A := |Real.log (C / ‖h 0‖)| + 1) (c := c) (by positivity) hc (by
      intro z
      have h6 := hb z
      rw [key z, norm_mul, norm_exp] at h6
      have h7 : Real.exp (p z).re ≤ C / ‖h 0‖ * Real.exp (c * ‖z‖) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h00]; linarith
      have h8 := Real.log_le_log (Real.exp_pos _) h7
      rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp] at h8
      linarith [le_abs_self (Real.log (C / ‖h 0‖))])
  exact ⟨b, fun z => by rw [key z, hb' z]⟩

/-- An entire function of exponential growth which is bounded on the imaginary axis and
vanishes at the origin has another zero. -/
lemma exists_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 0) {C c B : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, ‖F z‖ ≤ C * Real.exp (c * ‖z‖)) (hI : ∀ t : ℝ, ‖F (t * I)‖ ≤ B) :
    ∃ z, z ≠ 0 ∧ F z = 0 := by
  by_contra hcon
  push Not at hcon
  have han : AnalyticAt ℂ F 0 := hF.analyticAt 0
  have htop : analyticOrderAt F 0 ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz, hz'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hcon z hz' hz
  obtain ⟨g, hg, hg0, hgF⟩ := han.analyticOrderAt_ne_top.1 htop
  set n := analyticOrderNatAt F 0
  simp only [sub_zero, smul_eq_mul] at hgF
  have hn : n ≠ 0 := by
    intro hn
    have := hgF.self_of_nhds
    rw [h0, hn] at this
    simp at this
    exact hg0 this.symm
  let h : ℂ → ℂ := fun z => if z = 0 then g 0 else F z / z ^ n
  have hhz : ∀ z, z ≠ 0 → h z = F z / z ^ n := fun z hz => if_neg hz
  have hh0 : h 0 = g 0 := if_pos rfl
  have hhg : h =ᶠ[𝓝 0] g := by
    filter_upwards [hgF] with z hz
    by_cases h2 : z = 0
    · rw [h2, hh0]
    · rw [hhz z h2, hz]; field_simp
  have hFh : ∀ z, F z = z ^ n * h z := by
    intro z
    by_cases h2 : z = 0
    · rw [h2, h0, zero_pow hn, zero_mul]
    · rw [hhz z h2]; field_simp
  have hhd : Differentiable ℂ h := by
    intro z
    by_cases h2 : z = 0
    · rw [h2]; exact (hhg.differentiableAt_iff).2 hg.differentiableAt
    · have : h =ᶠ[𝓝 z] fun z => F z / z ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h2] with w hw using hhz w hw
      refine (this.differentiableAt_iff).2 ?_
      exact (hF z).div (by fun_prop) (pow_ne_zero _ h2)
  have hhne : ∀ z, h z ≠ 0 := by
    intro z
    by_cases h2 : z = 0
    · rw [h2, hh0]; exact hg0
    · rw [hhz z h2]; exact div_ne_zero (hcon z h2) (pow_ne_zero _ h2)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hhd.continuous.continuousOn
  have hgr : ∀ z, ‖h z‖ ≤ max K C * Real.exp (c * ‖z‖) := by
    intro z
    rcases le_total ‖z‖ 1 with h2 | h2
    · have h3 := hK z (by simpa using h2)
      have h4 : 1 ≤ Real.exp (c * ‖z‖) := Real.one_le_exp (by positivity)
      have h5 : 0 ≤ K := (norm_nonneg _).trans h3
      have := le_max_left K C
      nlinarith
    · have h3 : ‖F z‖ = ‖z‖ ^ n * ‖h z‖ := by rw [hFh z, norm_mul, norm_pow]
      have h4 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ h2
      have h5 : ‖h z‖ ≤ ‖F z‖ := by
        rw [h3]; exact le_mul_of_one_le_left (norm_nonneg _) h4
      refine h5.trans ((hb z).trans ?_)
      gcongr
      exact le_max_right _ _
  obtain ⟨b, hb'⟩ := exp_form hhd hhne hc hgr
  have h00 : 0 < ‖h 0‖ := norm_pos_iff.2 (hhne 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hI 0)
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ (b * (s * I)).re := by
    rcases le_total 0 (b * I).re with h2 | h2
    · exact ⟨1, by simp, by simpa using h2⟩
    · exact ⟨-1, by simp, by simp at h2 ⊢; linarith⟩
  have hT1 : 1 ≤ B / ‖h 0‖ + 1 := by linarith [div_nonneg hB h00.le]
  set T := B / ‖h 0‖ + 1 with hT
  have h9 := hI (T * s)
  rw [hFh, hb', norm_mul, norm_mul, norm_pow, norm_exp] at h9
  have h10 : ‖((T * s : ℝ) : ℂ) * I‖ = T := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, mul_one,
      abs_of_nonneg (by linarith)]
  have h11 : 1 ≤ Real.exp (b * (((T * s : ℝ) : ℂ) * I)).re := by
    apply Real.one_le_exp
    have : b * (((T * s : ℝ) : ℂ) * I) = (T : ℂ) * (b * (s * I)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
    exact mul_nonneg (by linarith) hs'
  rw [h10] at h9
  have h12 : T ≤ T ^ n := le_self_pow₀ hT1 hn
  have h13 : T * ‖h 0‖ = B + ‖h 0‖ := by rw [hT]; field_simp
  have h14 : ‖h 0‖ ≤ ‖h 0‖ * Real.exp (b * (((T * s : ℝ) : ℂ) * I)).re :=
    le_mul_of_one_le_right h00.le h11
  have h15 : T * ‖h 0‖ ≤ T ^ n * (‖h 0‖ * Real.exp (b * (((T * s : ℝ) : ℂ) * I)).re) := by
    gcongr
  linarith

open MeasureTheory ProbabilityTheory in
/-- For a bounded random variable `X` the equation `E exp (z X) = 1`
has a nonzero complex solution. -/
lemma exists_exp_avg {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (X : α → ℝ) (hX : Measurable X) (R : ℝ) (hR : 0 ≤ R) (hXR : ∀ᵐ a ∂ν, |X a| ≤ R) :
    ∃ z : ℂ, z ≠ 0 ∧ ∫ a, exp (z * X a) ∂ν = 1 := by
  have hint : ∀ t : ℝ, Integrable (fun a => Real.exp (t * X a)) ν := by
    intro t
    refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * R)) ?_
    filter_upwards [hXR] with a ha
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.2
    calc t * X a ≤ |t * X a| := le_abs_self _
      _ = |t| * |X a| := abs_mul _ _
      _ ≤ _ := by gcongr
  have huniv : integrableExpSet X ν = univ := eq_univ_of_forall hint
  have hd : Differentiable ℂ (complexMGF X ν) := by
    intro z
    have := differentiableOn_complexMGF (X := X) (μ := ν)
    rw [huniv] at this
    simp only [interior_univ, mem_univ, ofPred_true] at this
    exact this.differentiableAt univ_mem
  have hbd : ∀ z, ‖complexMGF X ν z‖ ≤ Real.exp (R * |z.re|) := by
    intro z
    refine (norm_integral_le_of_norm_le_const (C := Real.exp (R * |z.re|)) ?_).trans (by simp)
    filter_upwards [hXR] with a ha
    rw [norm_exp]
    apply Real.exp_le_exp.2
    have : (z * (X a : ℂ)).re = z.re * X a := by simp
    rw [this]
    calc z.re * X a ≤ |z.re * X a| := le_abs_self _
      _ = |X a| * |z.re| := by rw [abs_mul, mul_comm]
      _ ≤ _ := by gcongr
  obtain ⟨z, hz, hz'⟩ := exists_zero (F := fun z => complexMGF X ν z - 1) (hd.sub_const 1)
    (by simp [complexMGF]) (C := 2) (c := R) (B := 2) hR
    (by
      intro z
      refine (norm_sub_le _ _).trans ?_
      have h1 := hbd z
      have h2 : Real.exp (R * |z.re|) ≤ Real.exp (R * ‖z‖) := by
        gcongr; exact Complex.abs_re_le_norm z
      have h3 : 1 ≤ Real.exp (R * ‖z‖) := Real.one_le_exp (by positivity)
      simp only [norm_one]
      linarith)
    (by
      intro t
      refine (norm_sub_le _ _).trans ?_
      have h1 := hbd (t * I)
      simp at h1
      simp only [norm_one]
      linarith)
  exact ⟨z, hz, by simpa [complexMGF, sub_eq_zero] using hz'⟩

open MeasureTheory InnerProductSpace OMA.S_mo_248612_c2

/-- The complex exponential of one coordinate. -/
noncomputable def g {n : ℕ} (i : Fin n) (z : ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  exp (z * (x i : ℂ))

lemma g_cont {n : ℕ} (i : Fin n) (z : ℂ) : Continuous (g i z) := by
  unfold g; fun_prop

lemma g_add {n : ℕ} (i : Fin n) (z : ℂ) (x y : EuclideanSpace ℝ (Fin n)) :
    g i z (x + y) = g i z x * exp (z * (y i : ℂ)) := by
  simp only [g, PiLp.add_apply, ofReal_add, mul_add, exp_add]

lemma g_laplacian {n : ℕ} (i : Fin n) (z : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (g i z) x = z ^ 2 * g i z x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
    z • (Complex.ofRealCLM.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hL : ∀ y, L y = z * (y i : ℂ) := fun y => by simp [L]
  have hg : ∀ y, HasFDerivAt (g i z) (g i z y • L) y := by
    intro y
    have h1 : HasFDerivAt (fun y => exp (L y)) (exp (L y) • L) y := L.hasFDerivAt.cexp
    have h2 : g i z = fun y => exp (L y) := funext fun y => by rw [hL]; rfl
    rw [h2]
    exact h1
  have hf : fderiv ℝ (g i z) = fun y => g i z y • L := funext fun y => (hg y).fderiv
  have hf2 : ∀ y, HasFDerivAt (fun y => g i z y • L) ((g i z y • L).smulRight L) y := fun y =>
    (hg y).smul_const L
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (g i z) (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, hf, (hf2 x).fderiv]
  rw [Finset.sum_eq_single i]
  · simp [hL]; ring
  · intro j _ hj
    simp [hL, hj.symm]
  · simp

lemma not_harmonic {n : ℕ} (i : Fin n) (z : ℂ) (hz : z ≠ 0) :
    ¬ (HarmonicOnNhd (fun x => (g i z x).re) univ ∧ HarmonicOnNhd (fun x => (g i z x).im) univ) := by
  rintro ⟨h1, h2⟩
  have h3 := (h1.comp_CLM (Complex.ofRealCLM)).add
    ((h2.comp_CLM (Complex.ofRealCLM)).comp_CLM (ContinuousLinearMap.mul ℝ ℂ I))
  have h4 : HarmonicOnNhd (g i z) univ := by
    convert h3 using 1
    funext x
    simp [mul_comm I]
  have h5 := (h4 0 (mem_univ _)).2.self_of_nhds
  rw [g_laplacian] at h5
  simp [g, hz] at h5

/-- If a property holds for the real and imaginary parts of the exponential, then it does not force
harmonicity. -/
lemma refute {n : ℕ} (i : Fin n) (z : ℂ) (hz : z ≠ 0) (P : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop)
    (h1 : P fun x => (g i z x).re) (h2 : P fun x => (g i z x).im) :
    ¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f → P f → HarmonicOnNhd f univ := fun h =>
  not_harmonic i z hz ⟨h _ (Complex.continuous_re.comp (g_cont i z)) h1,
    h _ (Complex.continuous_im.comp (g_cont i z)) h2⟩

lemma ball_avg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    ⨍ y in ball x ρ, f y = ⨍ y in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, f (x + y) := by
  have h1 : (fun y => x + y) ⁻¹' ball x ρ = ball 0 ρ := by ext y; simp [dist_eq_norm]
  have h2 := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x)
  rw [setAverage_eq, setAverage_eq, ← h1,
    h2.setIntegral_preimage_emb (measurableEmbedding_addLeft x) f (ball x ρ)]
  congr 2
  simp only [measureReal_def]
  rw [h2.measure_preimage measurableSet_ball.nullMeasurableSet]

/-- The averaging step: if `E exp (z Y_i) = 1` then real and imaginary part of the exponential are
reproduced by the average of the translates by `Y`. -/
lemma avg_parts {n : ℕ} (i : Fin n) (z : ℂ) {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (Y : α → EuclideanSpace ℝ (Fin n))
    (h : ∫ a, exp (z * (Y a i : ℂ)) ∂ν = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (g i z x).re = ∫ a, (g i z (x + Y a)).re ∂ν ∧ (g i z x).im = ∫ a, (g i z (x + Y a)).im ∂ν := by
  have h1 : Integrable (fun a => exp (z * (Y a i : ℂ))) ν := by
    by_contra h2
    rw [integral_undef h2] at h
    exact zero_ne_one h
  have h3 : ∫ a, g i z (x + Y a) ∂ν = g i z x := by
    simp only [g_add, integral_const_mul, h, mul_one]
  have h4 : Integrable (fun a => g i z (x + Y a)) ν := by
    simp only [g_add]; exact h1.const_mul _
  constructor
  · exact (congrArg re h3).symm.trans (Complex.reCLM.integral_comp_comm h4).symm
  · exact (congrArg im h3).symm.trans (Complex.imCLM.integral_comp_comm h4).symm

lemma abs_coord_le {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

lemma ball_case {n : ℕ} (i : Fin n) (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        (∀ x, BallMeanValueAt f x ρ) → HarmonicOnNhd f univ := by
  let m : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (ball 0 ρ)
  have hm : m univ ≠ 0 := by
    simp only [m, Measure.restrict_apply_univ]; exact (measure_ball_pos _ _ hρ).ne'
  have hm' : m univ ≠ ⊤ := by
    simp only [m, Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
  have : IsProbabilityMeasure ((m univ)⁻¹ • m) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hm hm'⟩
  obtain ⟨z, hz, hz'⟩ := exists_exp_avg ((m univ)⁻¹ • m) (fun y => y i) (by fun_prop) ρ hρ.le
    (by
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (abs_coord_le i y).trans (by simpa using (mem_ball_zero_iff.1 hy).le))
  refine refute i z hz (fun f => ∀ x, BallMeanValueAt f x ρ) (fun x => ?_) (fun x => ?_)
  · unfold BallMeanValueAt
    rw [ball_avg]
    exact (avg_parts i z _ (fun y => y) hz' x).1
  · unfold BallMeanValueAt
    rw [ball_avg]
    exact (avg_parts i z _ (fun y => y) hz' x).2

lemma sphere_case {n : ℕ} (i : Fin n) (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        (∀ x, SphereMeanValueAt f x ρ) → HarmonicOnNhd f univ := by
  have : Nonempty (Fin n) := ⟨i⟩
  let m := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hm : m univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
  have hm' : m univ ≠ ⊤ := measure_ne_top _ _
  have : IsProbabilityMeasure ((m univ)⁻¹ • m) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hm hm'⟩
  let Y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) := fun u => ρ • u.1
  obtain ⟨z, hz, hz'⟩ := exists_exp_avg ((m univ)⁻¹ • m) (fun u => Y u i)
    (by have : Continuous fun u => Y u i := by fun_prop
        exact this.measurable) ρ hρ.le
    (by
      refine Eventually.of_forall fun u => (abs_coord_le i _).trans ?_
      have : ‖u.1‖ = 1 := by simp
      simp only [Y, norm_smul, this, mul_one, Real.norm_eq_abs, abs_of_pos hρ, le_refl])
  exact refute i z hz (fun f => ∀ x, SphereMeanValueAt f x ρ)
    (fun x => (avg_parts i z _ Y hz' x).1) (fun x => (avg_parts i z _ Y hz' x).2)

end OMA.P_mo_248612_c2

theorem OMA.solution : type_of% @OMA.S_mo_248612_c2.main := by
  intro n hn ρ hρ
  exact ⟨OMA.P_mo_248612_c2.ball_case ⟨0, hn⟩ ρ hρ, OMA.P_mo_248612_c2.sphere_case ⟨0, hn⟩ ρ hρ⟩
