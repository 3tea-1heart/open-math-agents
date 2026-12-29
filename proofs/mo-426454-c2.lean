import OMAStatements.S_mo_426454_c2

/-!
Discrete Caccioppoli argument. Averaging the sub-mean value inequality for `u`, tested against
`χ² u` with a cutoff `χ`, bounds the `L²` norm of `χ (u(z + h) - u(z))` over all `h = t e^(iθ) w` by a
constant times `t` (`energy`). Moving the difference quotient to the test function and letting
`t → 0` gives `|∫ u ∂_w φ| ≤ C ‖φ‖₂` (`bound`). The Riesz theorem gives the derivative on smaller
balls (`local_deriv`), and these are glued (`glue`).
-/

namespace OMA.P_mo_426454_c2

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [ProperSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure on one period. -/
noncomputable def nu : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsFiniteMeasure nu := by unfold nu; infer_instance

/-- the shift by `t e^(iθ) w` -/
noncomputable def hh (w : E) (t θ : ℝ) : E := (circleMap 0 1 θ * (t : ℂ)) • w

lemma hh_cont (w : E) (t : ℝ) : Continuous (hh w t) := by
  unfold hh
  exact ((continuous_circleMap 0 1).mul continuous_const).smul continuous_const

lemma hh_norm (w : E) (hw : ‖w‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (θ : ℝ) : ‖hh w t θ‖ ≤ t := by
  unfold hh
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have : ‖circleMap 0 1 θ‖ = 1 := by simp
  rw [this, one_mul]
  exact mul_le_of_le_one_right ht hw

lemma hh_neg (w : E) (t θ : ℝ) : hh (-w) t θ = - hh w t θ := by simp [hh]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- indicator of the closed unit ball -/
noncomputable def ind (z : E) : ℝ := (Metric.closedBall (0 : E) 1).indicator (fun _ => 1) z

lemma ind_int : Integrable (fun p : ℝ × E => ind p.2) (nu.prod μ) := by
  have h : Integrable (fun z : E => ind z) μ := by
    unfold ind
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne))
  simpa using (integrable_const (1 : ℝ) (μ := nu)).mul_prod h

lemma ind_nonneg (z : E) : 0 ≤ ind z := by
  unfold ind; exact indicator_nonneg (fun _ _ => zero_le_one) z

lemma ind_one {z : E} (h : ‖z‖ ≤ 1) : ind z = 1 := by
  unfold ind; exact indicator_of_mem (by simpa using h) _

lemma int_of_bdd {f : ℝ × E → ℝ} (hf : Measurable f) (K : ℝ) (hK : ∀ p, |f p| ≤ K)
    (h0 : ∀ p, 1 < ‖p.2‖ → f p = 0) : Integrable f (nu.prod μ) := by
  refine ((ind_int μ).const_mul K).mono' hf.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : ‖p.2‖ ≤ 1
  · rw [ind_one h, mul_one]; exact hK p
  · rw [h0 p (not_le.1 h), abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hK p)) (ind_nonneg _)

lemma translate {F : ℝ × E → ℝ} (w : E) (t : ℝ) (h1 : Integrable F (nu.prod μ))
    (h2 : Integrable (fun p : ℝ × E => F (p.1, p.2 + hh w t p.1)) (nu.prod μ)) :
    ∫ p, F (p.1, p.2 + hh w t p.1) ∂(nu.prod μ) = ∫ p, F p ∂(nu.prod μ) := by
  rw [integral_prod _ h1, integral_prod _ h2]
  congr 1; ext θ
  exact integral_add_right_eq_self (fun z => F (θ, z)) (hh w t θ)

lemma shift_meas {f : E → ℝ} (hf : Measurable f) (w : E) (t : ℝ) :
    Measurable (fun p : ℝ × E => f (p.2 + hh w t p.1)) :=
  hf.comp (measurable_snd.add ((hh_cont w t).measurable.comp measurable_fst))

lemma psh_int {v η : E → ℝ} (hv : Measurable v) (hη : Measurable η) (M K : ℝ)
    (hM : ∀ z, |v z| ≤ M) (hK : ∀ z, |η z| ≤ K) (h0 : ∀ z, 0 ≤ η z)
    (hs : ∀ z, 1 < ‖z‖ → η z = 0) (w : E) (t : ℝ)
    (hp : ∀ z, η z ≠ 0 → v z ≤ Real.circleAverage (fun ζ : ℂ => v (z + ζ • ((t : ℂ) • w))) 0 1) :
    Integrable (fun p : ℝ × E => η p.2 * (v (p.2 + hh w t p.1) - v p.2)) (nu.prod μ) ∧
    0 ≤ ∫ p : ℝ × E, η p.2 * (v (p.2 + hh w t p.1) - v p.2) ∂(nu.prod μ) := by
  have hi : Integrable (fun p : ℝ × E => η p.2 * (v (p.2 + hh w t p.1) - v p.2)) (nu.prod μ) := by
    refine int_of_bdd μ ((hη.comp measurable_snd).mul
      ((shift_meas hv w t).sub (hv.comp measurable_snd))) (K * (M + M)) (fun p => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul (hK _) ((abs_sub _ _).trans (add_le_add (hM _) (hM _))) (abs_nonneg _)
        ((abs_nonneg _).trans (hK p.2))
    · intro p hp; simp [hs _ hp]
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  refine integral_nonneg fun z => ?_
  show 0 ≤ ∫ θ, η z * (v (z + hh w t θ) - v z) ∂nu
  rw [integral_const_mul]
  by_cases hz : η z = 0
  · simp [hz]
  refine mul_nonneg (h0 z) ?_
  have h3 := hp z hz
  have hm : Measurable fun θ => v (z + hh w t θ) :=
    hv.comp (measurable_const.add (hh_cont w t).measurable)
  have h4 : Integrable (fun θ => v (z + hh w t θ)) nu :=
    Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun θ => hM _)
  rw [integral_sub h4 (integrable_const _)]
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)] at h3
  have h5 : ∫ θ in Ioc 0 (2 * Real.pi), v (z + circleMap 0 1 θ • ((t : ℂ) • w))
      = ∫ θ, v (z + hh w t θ) ∂nu := by
    simp only [hh, mul_smul, nu]
  rw [h5, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  have h6 : ∫ _θ, v z ∂nu = v z * (2 * Real.pi) := by
    simp [nu, mul_comm, Real.pi_pos.le]
  rw [h6]; linarith

lemma alg (a b U V : ℝ) : (a * (V - U)) ^ 2 ≤
    -4 * (a ^ 2 * U * (V - U) + b ^ 2 * V * (U - V)) + 2 * (b - a) ^ 2 * (V + U) ^ 2 := by
  nlinarith [sq_nonneg ((a + b) * (V - U) + 2 * ((b - a) * (V + U))), sq_nonneg ((a - b) * (V - U)),
    sq_nonneg (b * (V - U))]

lemma energy {v χ : E → ℝ} (hv : Measurable v) (hχ : Measurable χ) (M L : ℝ) (hL : 0 ≤ L)
    (hv0 : ∀ z, 0 ≤ v z) (hM : ∀ z, v z ≤ M) (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (hLip : ∀ z y, |χ (z + y) - χ z| ≤ L * ‖y‖) (w : E) (hw : ‖w‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t)
    (hs : ∀ z, χ z ≠ 0 → ‖z‖ + t ≤ 1)
    (hp : ∀ z, χ z ≠ 0 → v z ≤ Real.circleAverage (fun ζ : ℂ => v (z + ζ • ((t : ℂ) • w))) 0 1)
    (hp' : ∀ z, χ z ≠ 0 →
      v z ≤ Real.circleAverage (fun ζ : ℂ => v (z + ζ • ((t : ℂ) • (-w)))) 0 1) :
    Integrable (fun p : ℝ × E => (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2) (nu.prod μ) ∧
    ∫ p : ℝ × E, (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2 ∂(nu.prod μ) ≤
      (8 * M ^ 2 * L ^ 2 * ∫ p : ℝ × E, ind p.2 ∂(nu.prod μ)) * t ^ 2 := by
  have hM0 : 0 ≤ M := (hv0 0).trans (hM 0)
  have hvM : ∀ z, |v z| ≤ M := fun z => by rw [abs_of_nonneg (hv0 z)]; exact hM z
  have hs' : ∀ z, 1 < ‖z‖ → χ z = 0 := fun z hz => by
    by_contra h; have := hs z h; linarith
  set η : E → ℝ := fun z => χ z ^ 2 * v z with hη
  have hηm : Measurable η := (hχ.pow_const 2).mul hv
  have hη0 : ∀ z, 0 ≤ η z := fun z => mul_nonneg (sq_nonneg _) (hv0 z)
  have hηK : ∀ z, |η z| ≤ M := fun z => by
    rw [abs_of_nonneg (hη0 z)]
    have : χ z ^ 2 ≤ 1 := pow_le_one₀ (hχ0 z) (hχ1 z)
    calc χ z ^ 2 * v z ≤ 1 * M := mul_le_mul this (hM z) (hv0 z) zero_le_one
      _ = M := one_mul M
  have hηs : ∀ z, 1 < ‖z‖ → η z = 0 := fun z hz => by simp [hη, hs' z hz]
  have hne : ∀ z, η z ≠ 0 → χ z ≠ 0 := fun z hz h => hz (by simp [hη, h])
  obtain ⟨i1, j1⟩ := psh_int μ hv hηm M M hvM hηK hη0 hηs w t (fun z hz => hp z (hne z hz))
  obtain ⟨i2, j2⟩ := psh_int μ hv hηm M M hvM hηK hη0 hηs (-w) t (fun z hz => hp' z (hne z hz))
  have hz1 : ∀ p : ℝ × E, χ (p.2 + hh w t p.1) ≠ 0 → ‖p.2‖ ≤ 1 := fun p h => by
    have h1 := hs _ h
    have h2 := hh_norm w hw t ht p.1
    have h3 : ‖p.2‖ ≤ ‖p.2 + hh w t p.1‖ + ‖hh w t p.1‖ := by
      simpa using norm_sub_le (p.2 + hh w t p.1) (hh w t p.1)
    linarith
  have hsh : ∀ p : ℝ × E, 1 < ‖p.2‖ → χ (p.2 + hh w t p.1) = 0 := fun p hp => by
    by_contra h; have := hz1 p h; linarith
  have i3 : Integrable (fun p : ℝ × E => η (p.2 + hh w t p.1) * (v p.2 - v (p.2 + hh w t p.1)))
      (nu.prod μ) := by
    refine int_of_bdd μ ((shift_meas hηm w t).mul
      ((hv.comp measurable_snd).sub (shift_meas hv w t))) (M * (M + M)) (fun p => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul (hηK _) ((abs_sub _ _).trans (add_le_add (hvM _) (hvM _))) (abs_nonneg _) hM0
    · intro p hp; simp [hη, hsh p hp]
  have e3 : ∫ p : ℝ × E, η (p.2 + hh w t p.1) * (v p.2 - v (p.2 + hh w t p.1)) ∂(nu.prod μ)
      = ∫ p : ℝ × E, η p.2 * (v (p.2 + hh (-w) t p.1) - v p.2) ∂(nu.prod μ) := by
    have := translate μ (F := fun p : ℝ × E => η p.2 * (v (p.2 + hh (-w) t p.1) - v p.2)) w t i2
      (by simpa [hh_neg] using i3)
    rw [← this]; simp [hh_neg]
  have i4 : Integrable (fun p : ℝ × E => (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2)
      (nu.prod μ) := by
    refine int_of_bdd μ (((hχ.comp measurable_snd).mul
      ((shift_meas hv w t).sub (hv.comp measurable_snd))).pow_const 2) ((1 * (M + M)) ^ 2)
      (fun p => ?_) ?_
    · rw [abs_pow, abs_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact mul_le_mul (by rw [abs_of_nonneg (hχ0 _)]; exact hχ1 _)
        ((abs_sub _ _).trans (add_le_add (hvM _) (hvM _))) (abs_nonneg _) zero_le_one
    · intro p hp; simp [hs' _ hp]
  refine ⟨i4, ?_⟩
  have key : ∀ p : ℝ × E, (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2 ≤
      -4 * (η p.2 * (v (p.2 + hh w t p.1) - v p.2)
        + η (p.2 + hh w t p.1) * (v p.2 - v (p.2 + hh w t p.1)))
      + (8 * M ^ 2 * L ^ 2 * t ^ 2) * ind p.2 := by
    intro p
    have h1 := alg (χ p.2) (χ (p.2 + hh w t p.1)) (v p.2) (v (p.2 + hh w t p.1))
    refine h1.trans ?_
    simp only [hη]
    refine add_le_add le_rfl ?_
    by_cases hb : ‖p.2‖ ≤ 1
    · rw [ind_one hb, mul_one]
      have h2 : (χ (p.2 + hh w t p.1) - χ p.2) ^ 2 ≤ (L * t) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hLip _ _).trans
          (mul_le_mul_of_nonneg_left (hh_norm w hw t ht _) hL)) 2
      have h3 : (v (p.2 + hh w t p.1) + v p.2) ^ 2 ≤ (2 * M) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (hv0 _) (hv0 _)) (by linarith [hM p.2, hM (p.2 + hh w t p.1)]) 2
      have := mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg _)
      nlinarith
    · rw [hsh p (not_le.1 hb), hs' _ (not_le.1 hb)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul]
      exact mul_nonneg (by positivity) (ind_nonneg _)
  have i5 : Integrable (fun p : ℝ × E => -4 * (η p.2 * (v (p.2 + hh w t p.1) - v p.2)
        + η (p.2 + hh w t p.1) * (v p.2 - v (p.2 + hh w t p.1)))) (nu.prod μ) :=
    (i1.add i3).const_mul (-4)
  have i6 : Integrable (fun p : ℝ × E => (8 * M ^ 2 * L ^ 2 * t ^ 2) * ind p.2) (nu.prod μ) :=
    (ind_int μ).const_mul _
  refine (integral_mono i4 (g := fun p : ℝ × E => -4 * (η p.2 * (v (p.2 + hh w t p.1) - v p.2)
        + η (p.2 + hh w t p.1) * (v p.2 - v (p.2 + hh w t p.1)))
      + (8 * M ^ 2 * L ^ 2 * t ^ 2) * ind p.2) (i5.add i6) key).trans ?_
  rw [integral_add i5 i6, integral_const_mul, integral_const_mul, integral_add i1 i3, e3]
  nlinarith

lemma quad {A P C : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (h : ∀ s : ℝ, 0 < s → A ≤ (s * P + C / s) / 2) : A ^ 2 ≤ P * C := by
  have h1 : ∀ s : ℝ, 0 ≤ P * (s * s) + (-2 * A) * s + C := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · nlinarith [mul_nonneg hP (mul_self_nonneg s), mul_nonneg hA (neg_nonneg.2 hs)]
    · have h2 := h s hs
      have h3 : s * C / s = C := by field_simp
      have h4 := mul_le_mul_of_nonneg_left h2 hs.le
      have h5 : s * ((s * P + C / s) / 2) = (s * s * P + C) / 2 := by field_simp
      rw [h5] at h4; nlinarith
  have h2 := discrim_le_zero h1
  unfold discrim at h2; nlinarith

lemma hh_smul (w : E) (t θ : ℝ) : hh w t θ = t • (circleMap 0 1 θ • w) := by
  unfold hh
  rw [mul_comm, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul]

lemma circ (w : E) (θ : ℝ) :
    circleMap 0 1 θ • w = Real.cos θ • w + Real.sin θ • (Complex.I • w) := by
  have : circleMap 0 1 θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp [circleMap, Complex.exp_mul_I]
  rw [this, add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]

lemma nu_cos : ∫ θ, Real.cos θ * Real.cos θ ∂nu = Real.pi := by
  have := integral_cos_sq (a := 0) (b := 2 * Real.pi)
  rw [intervalIntegral.integral_of_le (by positivity)] at this
  simp only [← sq, nu]; rw [this]; simp

lemma nu_sin : ∫ θ, Real.cos θ * Real.sin θ ∂nu = 0 := by
  have := integral_sin_mul_cos₁ (a := 0) (b := 2 * Real.pi)
  rw [intervalIntegral.integral_of_le (by positivity)] at this
  simp only [nu, mul_comm (Real.cos _)]; rw [this]; simp

/-- the key estimate, for a bounded function which vanishes outside the unit ball -/
lemma bound {v χ : E → ℝ} (hv : Measurable v) (hχ : Measurable χ) (M C δ : ℝ) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hM : ∀ z, |v z| ≤ M) (hvs : ∀ z, 1 < ‖z‖ → v z = 0) (w : E) (hw : ‖w‖ ≤ 1)
    (he : ∀ t, 0 < t → t ≤ δ →
      Integrable (fun p : ℝ × E => (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2) (nu.prod μ) ∧
      ∫ p : ℝ × E, (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2 ∂(nu.prod μ) ≤ C * t ^ 2)
    (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (h1 : ∀ z, φ z ≠ 0 → χ z = 1 ∧ ‖z‖ ≤ 1) :
    (∫ z, v z * fderiv ℝ φ z w ∂μ) ^ 2 ≤ (2 / Real.pi * C) * ∫ z, φ z ^ 2 ∂μ := by
  have hφc : Continuous φ := hφ.continuous
  have hφ0 : ∀ z, 1 < ‖z‖ → φ z = 0 := fun z hz => by
    by_contra h; have := (h1 z h).2; linarith
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, |φ z| ≤ B := by
    obtain ⟨B, hB⟩ := hφc.bounded_above_of_compact_support hc
    exact ⟨B, fun z => hB z⟩
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hdb : ∀ y z, |fderiv ℝ φ z y| ≤ L * ‖y‖ := fun y z =>
    ((fderiv ℝ φ z).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  have hvd : ∀ y, Integrable (fun z => v z * fderiv ℝ φ z y) μ := fun y => by
    have hi : Integrable (fun z : E => (M * (L * ‖y‖)) * (Metric.closedBall (0 : E) 1).indicator
        (fun _ => (1 : ℝ)) z) μ :=
      ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne))).const_mul _
    refine hi.mono' (hv.mul (hdc.clm_apply continuous_const).measurable).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : ‖z‖ ≤ 1
    · rw [indicator_of_mem (by simpa using h), mul_one]
      exact mul_le_mul (hM z) (hdb y z) (abs_nonneg _) hM0
    · rw [hvs z (not_le.1 h), indicator_of_notMem (by simpa using h)]; simp
  set I := ∫ z, v z * fderiv ℝ φ z w ∂μ with hI
  set Q := ∫ p : ℝ × E, φ p.2 ^ 2 ∂(nu.prod μ) with hQ
  have iQ : Integrable (fun p : ℝ × E => φ p.2 ^ 2) (nu.prod μ) := by
    refine int_of_bdd μ ((hφc.measurable.comp measurable_snd).pow_const 2) (B ^ 2) (fun p => ?_) ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
    · intro p hp; simp [hφ0 _ hp]
  have hQe : Q = (2 * Real.pi) * ∫ z, φ z ^ 2 ∂μ := by
    have := integral_prod_mul (μ := nu) (ν := μ) (fun _ : ℝ => (1 : ℝ)) (fun z => φ z ^ 2)
    simp only [one_mul] at this
    rw [hQ, this]; congr 1; simp [nu, Real.pi_pos.le]
  -- the sequence of difference quotients
  let F : ℝ → ℝ × E → ℝ := fun t p =>
    Real.cos p.1 * v p.2 * (t⁻¹ * (φ (p.2 + hh (-w) t p.1) - φ p.2))
  have hFe : ∀ t, 0 < t → t ≤ δ → ∀ s, 0 < s → |∫ p, F t p ∂(nu.prod μ)| ≤ (s * Q + C / s) / 2 := by
    intro t ht htδ s hs
    obtain ⟨ie, he⟩ := he t ht htδ
    have m1 : Measurable fun p : ℝ × E => Real.cos p.1 := Real.measurable_cos.comp measurable_fst
    have ia : Integrable (fun p : ℝ × E => Real.cos p.1 * v p.2 * φ p.2) (nu.prod μ) := by
      refine int_of_bdd μ ((m1.mul (hv.comp measurable_snd)).mul
        (hφc.measurable.comp measurable_snd)) (1 * M * B) (fun p => ?_) ?_
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (hM _) (abs_nonneg _) zero_le_one)
          (hB _) (abs_nonneg _) (by positivity)
      · intro p hp; simp [hφ0 _ hp]
    have ib : Integrable (fun p : ℝ × E => Real.cos p.1 * v p.2 * φ (p.2 + hh (-w) t p.1))
        (nu.prod μ) := by
      refine int_of_bdd μ ((m1.mul (hv.comp measurable_snd)).mul
        (shift_meas hφc.measurable (-w) t)) (1 * M * B) (fun p => ?_) ?_
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (hM _) (abs_nonneg _) zero_le_one)
          (hB _) (abs_nonneg _) (by positivity)
      · intro p hp; simp [hvs _ hp]
    have ic : Integrable (fun p : ℝ × E => Real.cos p.1 * v (p.2 + hh w t p.1) * φ p.2)
        (nu.prod μ) := by
      refine int_of_bdd μ ((m1.mul (shift_meas hv w t)).mul
        (hφc.measurable.comp measurable_snd)) (1 * M * B) (fun p => ?_) ?_
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one _) (hM _) (abs_nonneg _) zero_le_one)
          (hB _) (abs_nonneg _) (by positivity)
      · intro p hp; simp [hφ0 _ hp]
    have tr := translate μ
      (F := fun p : ℝ × E => Real.cos p.1 * v p.2 * φ (p.2 + hh (-w) t p.1)) w t ib
      (by simpa [hh_neg] using ic)
    simp only [hh_neg, add_neg_cancel_right] at tr
    have e1 : ∫ p, F t p ∂(nu.prod μ) = ∫ p : ℝ × E,
        t⁻¹ * (Real.cos p.1 * v (p.2 + hh w t p.1) * φ p.2 - Real.cos p.1 * v p.2 * φ p.2)
          ∂(nu.prod μ) := by
      rw [integral_const_mul, integral_sub ic ia, tr, ← integral_sub (by simpa [hh_neg] using ib) ia,
        ← integral_const_mul]
      congr 1; ext p; simp only [F, hh_neg]; ring
    rw [e1]
    have ig : Integrable (fun p : ℝ × E => (s / 2) * φ p.2 ^ 2 +
        (1 / (2 * s * t ^ 2)) * (χ p.2 * (v (p.2 + hh w t p.1) - v p.2)) ^ 2) (nu.prod μ) :=
      (iQ.const_mul _).add (ie.const_mul _)
    have h2 := norm_integral_le_of_norm_le (f := fun p : ℝ × E =>
        t⁻¹ * (Real.cos p.1 * v (p.2 + hh w t p.1) * φ p.2 - Real.cos p.1 * v p.2 * φ p.2)) ig
        (ae_of_all _ fun p => ?_)
    · refine h2.trans ?_
      rw [integral_add (iQ.const_mul _) (ie.const_mul _), integral_const_mul, integral_const_mul]
      have h3 : 1 / (2 * s * t ^ 2) * (C * t ^ 2) = C / s / 2 := by field_simp
      have h4 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (2 * s * t ^ 2))
      rw [h3] at h4
      calc _ ≤ s / 2 * Q + C / s / 2 := add_le_add le_rfl h4
        _ = _ := by ring
    · rw [Real.norm_eq_abs]
      by_cases h0 : φ p.2 = 0
      · simp only [h0, mul_zero, sub_self, abs_zero]; positivity
      rw [(h1 _ h0).1, one_mul]
      set d := v (p.2 + hh w t p.1) - v p.2
      have h5 : |t⁻¹ * (Real.cos p.1 * v (p.2 + hh w t p.1) * φ p.2 - Real.cos p.1 * v p.2 * φ p.2)|
          = |Real.cos p.1| * (|φ p.2| * (|d| / t)) := by
        rw [show t⁻¹ * (Real.cos p.1 * v (p.2 + hh w t p.1) * φ p.2 - Real.cos p.1 * v p.2 * φ p.2)
          = Real.cos p.1 * (φ p.2 * (d / t)) by simp only [d]; field_simp, abs_mul, abs_mul,
          abs_div, abs_of_pos ht]
      rw [h5]
      refine (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans ?_
      have h6 : 1 / (2 * s * t ^ 2) * d ^ 2 = (|d| / t) ^ 2 / (2 * s) := by
        rw [div_pow, sq_abs]; field_simp
      rw [h6, ← sq_abs (φ p.2)]
      have h7 : s / 2 * |φ p.2| ^ 2 + (|d| / t) ^ 2 / (2 * s) - |φ p.2| * (|d| / t)
          = (s * |φ p.2| - |d| / t) ^ 2 / (2 * s) := by field_simp; ring
      have : 0 ≤ (s * |φ p.2| - |d| / t) ^ 2 / (2 * s) := by positivity
      linarith
  -- the limit
  let G : ℝ × E → ℝ := fun p => Real.cos p.1 * v p.2 * fderiv ℝ φ p.2 (circleMap 0 1 p.1 • (-w))
  have hG : ∫ p, G p ∂(nu.prod μ) = - (Real.pi * I) := by
    have e2 : G = fun p => -(((Real.cos p.1 * Real.cos p.1) * (v p.2 * fderiv ℝ φ p.2 w)) +
        ((Real.cos p.1 * Real.sin p.1) * (v p.2 * fderiv ℝ φ p.2 (Complex.I • w)))) := by
      ext p
      simp only [G, smul_neg, map_neg, circ w, map_add, map_smul, smul_eq_mul]; ring
    have c1 : Integrable (fun θ => Real.cos θ * Real.cos θ) nu :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have c2 : Integrable (fun θ => Real.cos θ * Real.sin θ) nu :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    rw [e2, integral_neg, integral_add (c1.mul_prod (hvd w)) (c2.mul_prod (hvd (Complex.I • w))),
      integral_prod_mul (fun θ => Real.cos θ * Real.cos θ) (fun z => v z * fderiv ℝ φ z w),
      integral_prod_mul (fun θ => Real.cos θ * Real.sin θ)
        (fun z => v z * fderiv ℝ φ z (Complex.I • w)), nu_cos, nu_sin]
    simp [hI]
  let τ : ℕ → ℝ := fun n => δ * (1 / ((n : ℝ) + 1))
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ δ := fun n => by
    refine mul_le_of_le_one_right hδ.le ?_
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hτ : Tendsto τ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hτ0 n).ne'⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rwa [mul_zero] at this
  have hlim : Tendsto (fun n => ∫ p, F (τ n) p ∂(nu.prod μ)) atTop
      (𝓝 (∫ p, G p ∂(nu.prod μ))) := by
    refine tendsto_integral_of_dominated_convergence (fun p => (M * L) * ind p.2) (fun n => ?_)
      ((ind_int μ).const_mul _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · exact (((Real.measurable_cos.comp measurable_fst).mul (hv.comp measurable_snd)).mul
        (measurable_const.mul ((shift_meas hφc.measurable (-w) _).sub
          (hφc.measurable.comp measurable_snd)))).aestronglyMeasurable
    · simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases h : ‖p.2‖ ≤ 1
      · rw [ind_one h, mul_one]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) hM0
        · calc _ ≤ 1 * M := mul_le_mul (Real.abs_cos_le_one _) (hM _) (abs_nonneg _) zero_le_one
            _ = M := one_mul M
        · rw [abs_mul, abs_of_pos (inv_pos.2 (hτ0 n)), inv_mul_le_iff₀ (hτ0 n)]
          have h2 := hL.norm_sub_le (p.2 + hh (-w) (τ n) p.1) p.2
          rw [add_sub_cancel_left] at h2
          refine h2.trans ?_
          rw [mul_comm (τ n)]
          exact mul_le_mul_of_nonneg_left (hh_norm _ (by simpa using hw) _ (hτ0 n).le _) L.2
      · rw [hvs _ (not_le.1 h)]
        simp only [abs_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hM0 L.2) (ind_nonneg _)
    · simp only [F, G]
      refine Tendsto.const_mul _ ?_
      have hd : HasDerivAt (fun t : ℝ => φ (p.2 + t • (circleMap 0 1 p.1 • (-w))))
          (fderiv ℝ φ p.2 (circleMap 0 1 p.1 • (-w))) 0 := by
        have h3 : HasFDerivAt φ (fderiv ℝ φ p.2) p.2 :=
          (hφ.differentiable (by simp) p.2).hasFDerivAt
        exact h3.hasLineDerivAt _
      have h4 := hd.tendsto_slope_zero.comp hτ
      refine h4.congr fun n => ?_
      simp [hh_smul]
  have hfin : ∀ s : ℝ, 0 < s → |Real.pi * I| ≤ (s * Q + C / s) / 2 := by
    intro s hs
    have h2 := le_of_tendsto hlim.abs (Eventually.of_forall fun n => hFe _ (hτ0 n) (hτ1 n) s hs)
    rwa [hG, abs_neg] at h2
  have h3 := quad (P := Q) (integral_nonneg fun p => sq_nonneg _) hC (abs_nonneg _) hfin
  rw [sq_abs, hQe, mul_pow] at h3
  have hπ := Real.pi_pos
  have h4 : I ^ 2 = (Real.pi ^ 2 * I ^ 2) / Real.pi ^ 2 := by field_simp
  rw [h4, div_le_iff₀ (by positivity)]
  refine h3.trans (le_of_eq ?_)
  field_simp

lemma riesz {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : S →ₗ[ℝ] H) (T : S →ₗ[ℝ] ℝ) (K : ℝ)
    (h : ∀ x, |T x| ≤ K * ‖ι x‖) : ∃ g : H, ∀ x, T x = inner ℝ g (ι x) := by
  have hk : LinearMap.ker ι ≤ LinearMap.ker T := fun x hx => by
    have := h x
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hx, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let T' : LinearMap.range ι →ₗ[ℝ] ℝ :=
    ((LinearMap.ker ι).liftQ T hk).comp ι.quotKerEquivRange.symm.toLinearMap
  have hT' : ∀ x, T' ⟨ι x, LinearMap.mem_range_self ι x⟩ = T x := fun x => by
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    simp
  let f : StrongDual ℝ (LinearMap.range ι) := T'.mkContinuous K (by
    rintro ⟨y, x, rfl⟩
    rw [hT']; exact h x)
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (𝕜 := ℝ) (LinearMap.range ι) f
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hT' x]
  exact (hg ⟨ι x, LinearMap.mem_range_self ι x⟩).symm

/-- The estimate on a smaller ball for a function which is plurisubharmonic and at least `1`. -/
lemma local_bound {u : E → ℝ} (hus : UpperSemicontinuousOn u (Metric.ball 0 1))
    (hpsh : ∀ z w : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ Metric.ball (0 : E) 1) →
      u z ≤ Real.circleAverage (fun ζ : ℂ => u (z + ζ • w)) 0 1)
    (h1 : ∀ z ∈ Metric.ball (0 : E) 1, 1 ≤ u z) (w : E) (hw : ‖w‖ ≤ 1) (r : ℝ) (hr : r < 1) :
    ∃ (v : E → ℝ) (M K : ℝ), Measurable v ∧ (∀ z, |v z| ≤ M) ∧
      (∀ z ∈ Metric.ball (0 : E) r, v z = u z) ∧ 0 ≤ K ∧
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 r →
        (∫ z, v z * fderiv ℝ φ z w ∂μ) ^ 2 ≤ K * ∫ z, φ z ^ 2 ∂μ := by
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ r + 2 * δ < 1 := ⟨(1 - r) / 3, by linarith, by linarith⟩
  set s : Set E := Metric.closedBall 0 (r + 2 * δ) with hsdef
  have hsm : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hsub : s ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hδr
  have hus' : UpperSemicontinuousOn u s := hus.mono hsub
  obtain ⟨M, hM⟩ := hus'.bddAbove_of_isCompact (isCompact_closedBall _ _)
  have hM' : ∀ z ∈ s, u z ≤ M := fun z hz => hM (mem_image_of_mem u hz)
  set v : E → ℝ := s.indicator u with hvdef
  have hvm : Measurable v := by
    refine measurable_of_restrict_of_restrict_compl hsm ?_ ?_
    · have : s.domRestrict v = s.domRestrict u := by
        ext z; exact indicator_of_mem z.2 u
      rw [this]
      exact (upperSemicontinuousOn_iff_restrict.2 hus').measurable
    · have : sᶜ.domRestrict v = fun _ => 0 := by
        ext z; exact indicator_of_notMem z.2 u
      rw [this]; exact measurable_const
  have hvin : ∀ z, ‖z‖ ≤ r + 2 * δ → v z = u z := fun z hz =>
    indicator_of_mem (by simpa [hsdef] using hz) u
  have hv0 : ∀ z, 0 ≤ v z := fun z =>
    indicator_nonneg (fun y hy => zero_le_one.trans (h1 y (hsub hy))) z
  have hvM : ∀ z, v z ≤ |M| := fun z => by
    by_cases hz : z ∈ s
    · rw [hvdef, indicator_of_mem hz]; exact (hM' z hz).trans (le_abs_self _)
    · rw [hvdef, indicator_of_notMem hz]; exact abs_nonneg _
  have hvs : ∀ z, 1 < ‖z‖ → v z = 0 := fun z hz =>
    indicator_of_notMem (fun h => by
      have : ‖z‖ ≤ r + 2 * δ := by simpa [hsdef] using h
      linarith) u
  let χ : E → ℝ := fun z => max 0 (min 1 ((r + δ - ‖z‖) / δ))
  have hχ0 : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
  have hχ1 : ∀ z, χ z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  have hχm : Measurable χ := by
    have : Continuous χ := by fun_prop
    exact this.measurable
  have hχne : ∀ z, χ z ≠ 0 → ‖z‖ ≤ r + δ := fun z hz => by
    by_contra h
    apply hz
    refine max_eq_left ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hχr : ∀ z, ‖z‖ ≤ r → χ z = 1 := fun z hz => by
    have : 1 ≤ (r + δ - ‖z‖) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [χ, min_eq_left this]; simp
  have hLip : ∀ z y, |χ (z + y) - χ z| ≤ (1 / δ) * ‖y‖ := fun z y => by
    have e1 : |χ (z + y) - χ z| ≤ |(r + δ - ‖z + y‖) / δ - (r + δ - ‖z‖) / δ| := by
      simp only [χ]
      rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
      exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))
    refine e1.trans ?_
    rw [← sub_div, abs_div, abs_of_pos hδ, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
    have := abs_norm_sub_norm_le z (z + y)
    rw [show r + δ - ‖z + y‖ - (r + δ - ‖z‖) = ‖z‖ - ‖z + y‖ by ring]
    simpa using this
  have hps : ∀ y : E, ‖y‖ ≤ 1 → ∀ t, 0 < t → t ≤ δ → ∀ z, χ z ≠ 0 →
      v z ≤ Real.circleAverage (fun ζ : ℂ => v (z + ζ • ((t : ℂ) • y))) 0 1 := by
    intro y hy t ht htδ z hz
    have hn : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖z + ζ • ((t : ℂ) • y)‖ ≤ r + 2 * δ := fun ζ hζ => by
      have a1 : ‖ζ • ((t : ℂ) • y)‖ ≤ δ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        calc ‖ζ‖ * (t * ‖y‖) ≤ 1 * (δ * 1) := by gcongr
          _ = δ := by ring
      have := norm_add_le z (ζ • ((t : ℂ) • y))
      linarith [hχne z hz]
    have h2 := hpsh z ((t : ℂ) • y) (fun ζ hζ => by
      rw [mem_ball_zero_iff]; exact (hn ζ hζ).trans_lt hδr)
    rw [hvin z (by linarith [hχne z hz])]
    refine h2.trans (le_of_eq ?_)
    simp only [Real.circleAverage_def]
    congr 2; ext θ
    exact (hvin _ (hn _ (by simp))).symm
  set C : ℝ := 8 * |M| ^ 2 * (1 / δ) ^ 2 * ∫ p : ℝ × E, ind p.2 ∂(nu.prod μ) with hCdef
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun p => ind_nonneg _)
  refine ⟨v, |M|, 2 / Real.pi * C, hvm, fun z => ?_, fun z hz => ?_, by positivity, ?_⟩
  · rw [abs_of_nonneg (hv0 z)]; exact hvM z
  · have : ‖z‖ < r := by simpa using hz
    exact hvin z (by linarith)
  intro φ hφ hc hs
  refine bound μ hvm hχm |M| C δ hC hδ (fun z => by rw [abs_of_nonneg (hv0 z)]; exact hvM z) hvs
    w hw (fun t ht htδ => ?_) φ hφ hc (fun z hz => ?_)
  · exact energy μ hvm hχm |M| (1 / δ) (by positivity) hv0 hvM hχ0 hχ1 hLip w hw t ht.le
      (fun z hz => by linarith [hχne z hz]) (hps w hw t ht htδ)
      (hps (-w) (by simpa using hw) t ht htδ)
  · have : ‖z‖ < r := by simpa using hs (subset_tsupport φ hz)
    exact ⟨hχr z this.le, by linarith⟩

/-- test functions on the ball of radius `r` -/
def tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    Submodule ℝ (E → ℝ) where
  carrier := {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball 0 r}
  zero_mem' := ⟨contDiff_const, (HasCompactSupport.zero : HasCompactSupport (fun _ : E => (0 : ℝ))), by simp [tsupport]⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add _ _).trans (union_subset ha.2.2 hb.2.2)⟩
  smul_mem' := fun c φ h => ⟨contDiff_const.smul h.1, h.2.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.2.2⟩

lemma local_deriv {u : E → ℝ} (hus : UpperSemicontinuousOn u (Metric.ball 0 1))
    (hpsh : ∀ z w : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ Metric.ball (0 : E) 1) →
      u z ≤ Real.circleAverage (fun ζ : ℂ => u (z + ζ • w)) 0 1)
    (h1 : ∀ z ∈ Metric.ball (0 : E) 1, 1 ≤ u z) (w : E) (hw : ‖w‖ ≤ 1) (r : ℝ) (hr : r < 1) :
    ∃ g : E → ℝ, MemLp g 2 μ ∧ ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r →
        ∫ z, u z * fderiv ℝ φ z w ∂μ = - ∫ z, g z * φ z ∂μ := by
  obtain ⟨v, M, K, hvm, hvM, hvu, hK, hb⟩ := local_bound μ hus hpsh h1 w hw r hr
  have hL2 : ∀ φ : tests E r, MemLp (φ : E → ℝ) 2 μ := fun φ =>
    φ.2.1.continuous.memLp_of_hasCompactSupport φ.2.2.1
  have hint : ∀ φ : tests E r, Integrable (fun z => v z * fderiv ℝ (φ : E → ℝ) z w) μ := fun φ => by
    have hd : Continuous fun z => fderiv ℝ (φ : E → ℝ) z w :=
      (φ.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi : Integrable (fun z => fderiv ℝ (φ : E → ℝ) z w) μ :=
      hd.integrable_of_hasCompactSupport (φ.2.2.1.fderiv_apply ℝ w)
    exact hi.bdd_mul hvm.aestronglyMeasurable (ae_of_all _ fun z => hvM z)
  have hdiff : ∀ (φ : tests E r) z, DifferentiableAt ℝ (φ : E → ℝ) z := fun φ z =>
    φ.2.1.differentiable (by simp) z
  let ι : tests E r →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun φ => (hL2 φ).toLp _
      map_add' := fun φ ψ => rfl
      map_smul' := fun c φ => rfl }
  let T : tests E r →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ z, v z * fderiv ℝ (φ : E → ℝ) z w ∂μ
      map_add' := fun φ ψ => by
        rw [← integral_add (hint φ) (hint ψ)]
        congr 1; ext z
        rw [Submodule.coe_add, fderiv_add (hdiff φ z) (hdiff ψ z)]
        simp [mul_add]
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; ext z
        rw [Submodule.coe_smul, fderiv_const_smul (hdiff φ z)]
        simp; ring }
  have hin : ∀ (g : Lp ℝ 2 μ) (φ : tests E r), inner ℝ g (ι φ) = ∫ z, g z * (φ : E → ℝ) z ∂μ := by
    intro g φ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL2 φ).coeFn_toLp] with z hz
    show inner ℝ (g z) (((hL2 φ).toLp _ : Lp ℝ 2 μ) z) = _
    rw [hz]; simp [mul_comm]
  obtain ⟨g, hg⟩ := riesz ι T (Real.sqrt K) (fun φ => by
    have h2 : ‖ι φ‖ ^ 2 = ∫ z, (φ : E → ℝ) z ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, hin]
      refine integral_congr_ae ?_
      filter_upwards [(hL2 φ).coeFn_toLp] with z hz
      show ((hL2 φ).toLp _ : Lp ℝ 2 μ) z * _ = _
      rw [hz]; ring
    have h3 := hb φ φ.2.1 φ.2.2.1 φ.2.2.2
    rw [← h2] at h3
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK]; exact h3)
  refine ⟨fun z => - g z, (Lp.memLp g).neg, fun φ hφ hc hs => ?_⟩
  have h4 := hg ⟨φ, hφ, hc, hs⟩
  rw [hin] at h4
  have h5 : ∫ z, u z * fderiv ℝ φ z w ∂μ = ∫ z, v z * fderiv ℝ φ z w ∂μ := by
    congr 1; ext z
    by_cases hz : z ∈ tsupport φ
    · rw [hvu z (hs hz)]
    · have : fderiv ℝ φ z = 0 := by
        by_contra h; exact hz (support_fderiv_subset ℝ h)
      simp [this]
  rw [h5]
  refine Eq.trans h4 ?_
  simp [integral_neg]

/-- the radii `1 - 1/(n+2)` -/
noncomputable def rad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma rad_lt (n : ℕ) : rad n < 1 := by unfold rad; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
                                       linarith

lemma rad_mono : Monotone rad := fun m n h => by
  unfold rad
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  gcongr

lemma exists_rad {K : Set E} (hK : IsCompact K) (hs : K ⊆ Metric.ball 0 1) :
    ∃ n, K ⊆ Metric.ball 0 (rad n) := by
  refine hK.elim_directed_cover (fun n => Metric.ball (0 : E) (rad n)) (fun n => Metric.isOpen_ball)
    (fun z hz => ?_) (Monotone.directed_le fun m n h => Metric.ball_subset_ball (rad_mono h))
  have h1 : ‖z‖ < 1 := by simpa using hs hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
  refine mem_iUnion.2 ⟨n, ?_⟩
  rw [mem_ball_zero_iff]; unfold rad
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; norm_num
  linarith

lemma glue {u : E → ℝ} (hus : UpperSemicontinuousOn u (Metric.ball 0 1))
    (hpsh : ∀ z w : E, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ Metric.ball (0 : E) 1) →
      u z ≤ Real.circleAverage (fun ζ : ℂ => u (z + ζ • w)) 0 1)
    (h1 : ∀ z ∈ Metric.ball (0 : E) 1, 1 ≤ u z) (w : E) (hw : ‖w‖ ≤ 1) :
    ∃ g : E → ℝ, (∀ K ⊆ Metric.ball (0 : E) 1, IsCompact K → MemLp g 2 (μ.restrict K)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 1 →
        ∫ z in Metric.ball 0 1, u z * lineDeriv ℝ φ z w ∂μ
          = - ∫ z in Metric.ball 0 1, g z * φ z ∂μ := by
  classical
  choose G hG2 hGd using fun n => local_deriv μ hus hpsh h1 w hw (rad n) (rad_lt n)
  have hag : ∀ m n, m ≤ n → ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : E) (rad m) → G m z = G n z := by
    intro m n hmn
    have hd : LocallyIntegrable (fun z => G m z - G n z) μ :=
      ((hG2 m).sub (hG2 n)).locallyIntegrable (by norm_num)
    have := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
      (U := Metric.ball (0 : E) (rad m)) (hd.locallyIntegrableOn _) (fun φ hφ hc hs => ?_)
    · filter_upwards [this] with z hz hzm
      exact sub_eq_zero.1 (hz hzm)
    have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hc
    have a1 := hGd m φ hφ hc hs
    have a2 := hGd n φ hφ hc (hs.trans (Metric.ball_subset_ball (rad_mono hmn)))
    have b1 : Integrable (fun z => G m z * φ z) μ := (hG2 m).integrable_mul hφ2
    have b2 : Integrable (fun z => G n z * φ z) μ := (hG2 n).integrable_mul hφ2
    have : ∫ z, φ z • (G m z - G n z) ∂μ = ∫ z, G m z * φ z ∂μ - ∫ z, G n z * φ z ∂μ := by
      rw [← integral_sub b1 b2]; congr 1; ext z; rw [smul_eq_mul]; ring
    rw [this]; linarith
  let g : E → ℝ := fun z =>
    if h : ∃ n, z ∈ Metric.ball (0 : E) (rad n) then G (Nat.find h) z else 0
  have hg : ∀ n, ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : E) (rad n) → g z = G n z := by
    intro n
    have : ∀ᵐ z ∂μ, ∀ m, m ≤ n → z ∈ Metric.ball (0 : E) (rad m) → G m z = G n z :=
      ae_all_iff.2 fun m => by
        by_cases hmn : m ≤ n
        · filter_upwards [hag m n hmn] with z hz _ using hz
        · exact ae_of_all _ fun z h => absurd h hmn
    filter_upwards [this] with z hz hzn
    have h : ∃ n, z ∈ Metric.ball (0 : E) (rad n) := ⟨n, hzn⟩
    simp only [g, dif_pos h]
    exact hz _ (Nat.find_min' h hzn) (Nat.find_spec h)
  refine ⟨g, fun K hK hKc => ?_, fun φ hφ hc hs => ?_⟩
  · obtain ⟨n, hn⟩ := exists_rad hKc hK
    refine ((hG2 n).restrict K).ae_eq ?_
    refine (ae_restrict_iff' hKc.measurableSet).2 ?_
    filter_upwards [hg n] with z hz hzK using (hz (hn hzK)).symm
  · obtain ⟨n, hn⟩ := exists_rad hc hs
    have h0 : ∀ z, z ∉ tsupport φ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
    have hd : ∀ z, lineDeriv ℝ φ z w = fderiv ℝ φ z w := fun z =>
      (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
    have hd0 : ∀ z, z ∉ tsupport φ → fderiv ℝ φ z w = 0 := fun z hz => by
      have : fderiv ℝ φ z = 0 := by
        by_contra h; exact hz (support_fderiv_subset ℝ h)
      simp [this]
    simp only [hd]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [hd0 z (fun h => hz (hs h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [h0 z (fun h => hz (hs h)), mul_zero]), hGd n φ hφ hc hn]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg n] with z hz
    by_cases h : z ∈ tsupport φ
    · rw [hz (hn h)]
    · rw [h0 z h, mul_zero, mul_zero]

end OMA.P_mo_426454_c2

open OMA.S_mo_426454_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_426454_c2.main := by
  intro k u hu h1 i
  have h := fun w hw => OMA.P_mo_426454_c2.glue MeasureTheory.volume hu.1 hu.2 h1 w hw
  exact ⟨h _ (by simp), h _ (by simp)⟩
