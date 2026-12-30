import OMAStatements.S_mo_457020_c2

namespace OMA.P_mo_457020_c2

open MeasureTheory Metric Set TestFunction
open scoped Distributions ContDiff
open OMA.S_mo_457020_c2

noncomputable def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

noncomputable def p (x : Plane) : ℝ := Real.exp ((‖x‖ ^ 2)⁻¹)

noncomputable def f (x : Plane) : ℂ := Complex.exp (Complex.I * (p x : ℂ))

noncomputable def q (x : Plane) : ℝ := p x * (-(2 * ((‖x‖ ^ 2) ^ 2)⁻¹))

noncomputable def D (i : Fin 2) (x : Plane) : ℂ :=
  f x * (Complex.I * ((q x * x i : ℝ) : ℂ))

noncomputable def g (x : Plane) : ℂ := D 0 x + Complex.I * D 1 x

lemma norm_f (x : Plane) : ‖f x‖ = 1 := by
  unfold f; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma sq_ne {x : Plane} (hx : x ≠ 0) : ‖x‖ ^ 2 ≠ 0 := by
  simpa using hx

lemma contDiffAt_p {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ p x := by
  unfold p
  exact (((contDiff_norm_sq ℝ).contDiffAt).inv (sq_ne hx)).exp

lemma contDiffAt_f {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x := by
  unfold f
  exact (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_p hx))).cexp

lemma contDiffAt_D (i : Fin 2) {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (D i) x := by
  unfold D
  have h1 : ContDiffAt ℝ ∞ (fun x : Plane => q x * x i) x := by
    unfold q
    refine ((contDiffAt_p hx).mul (contDiffAt_const.mul
      ((((contDiff_norm_sq ℝ).contDiffAt).pow 2).inv (pow_ne_zero 2 (sq_ne hx)))).neg).mul ?_
    exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  exact (contDiffAt_f hx).mul (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x h1))

lemma contDiffAt_g {x : Plane} (hx : x ≠ 0) : ContDiffAt ℝ ∞ g x :=
  (contDiffAt_D 0 hx).add (contDiffAt_const.mul (contDiffAt_D 1 hx))

lemma fderiv_f (i : Fin 2) {x : Plane} (hx : x ≠ 0) : fderiv ℝ f x (e i) = D i x := by
  have h0 : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((Real.exp (s⁻¹) : ℝ) : ℂ)))
      (f x * (Complex.I * ((p x * (-((‖x‖ ^ 2) ^ 2)⁻¹) : ℝ) : ℂ))) (‖x‖ ^ 2) := by
    have h2 := ((hasDerivAt_inv (sq_ne hx)).exp).ofReal_comp
    exact (h2.const_mul Complex.I).cexp
  have h3 := h1.hasFDerivAt.comp x h0
  have h4 : fderiv ℝ f x = _ := h3.fderiv
  rw [h4]
  have h5 : inner ℝ x (e i) = x i := by
    unfold e; rw [EuclideanSpace.inner_single_right]; simp
  simp only [_root_.smul_apply, innerSL_apply_apply,
    h5, D, q, Complex.real_smul, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.comp_apply]
  push_cast
  simp
  ring

lemma norm_g_sq (x : Plane) : ‖g x‖ ^ 2 = q x ^ 2 * ‖x‖ ^ 2 := by
  have h : g x = f x * (Complex.I * (q x : ℂ)) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := by
    unfold g D; push_cast; ring
  rw [h, norm_mul, norm_mul, norm_f, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, one_mul,
    mul_pow, Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- non-integrability -/
lemma not_int (k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ IntegrableOn (fun x : Plane => ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) (ball 0 r \ {0}) := by
  intro H
  have H1 : IntegrableOn (fun x : Plane => ‖x‖ ^ (2 * k) * ‖g x‖ ^ 2) (ball 0 r) :=
    H.congr_set_ae (sdiff_null_ae_eq_self (measure_singleton 0)).symm
  let F : ℝ → ℝ := fun t => t ^ (2 * k) *
    ((Real.exp ((t ^ 2)⁻¹) * (-(2 * ((t ^ 2) ^ 2)⁻¹))) ^ 2 * t ^ 2)
  have H2 : IntegrableOn (fun x : Plane => F ‖x‖) (ball 0 r) := by
    refine H1.congr_fun (fun x _ => ?_) measurableSet_ball
    simp only [norm_g_sq]; rfl
  rw [integrableOn_fun_norm_addHaar] at H2
  have H3 : IntegrableOn (fun t : ℝ => t ^ (-5 : ℝ)) (Ioo 0 r) := by
    have H4 := H2.const_mul ((k.factorial : ℝ) / 4)
    refine Integrable.mono' H4 ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      have hfin : Module.finrank ℝ Plane = 2 := by simp [Plane]
      rw [Real.norm_of_nonneg (by positivity), hfin]
      have e1 : t ^ (-5 : ℝ) = (t ^ 5)⁻¹ := by
        rw [Real.rpow_neg ht0.le]; norm_cast
      have e2 : ((t ^ 2)⁻¹) ^ k / k.factorial ≤ Real.exp ((t ^ 2)⁻¹) :=
        Real.pow_div_factorial_le_exp _ (by positivity) k
      have e3 : 1 ≤ Real.exp ((t ^ 2)⁻¹) := Real.one_le_exp (by positivity)
      have e4 : ((t ^ 2)⁻¹) ^ k / k.factorial ≤ Real.exp ((t ^ 2)⁻¹) ^ 2 := by nlinarith
      have hk : (0 : ℝ) < k.factorial := by positivity
      have e5 : 1 ≤ k.factorial * (t ^ (2 * k) * Real.exp ((t ^ 2)⁻¹) ^ 2) := by
        rw [div_le_iff₀ hk, inv_pow, inv_le_iff_one_le_mul₀ (by positivity), ← pow_mul] at e4
        linarith
      rw [e1]
      have e6 : (k.factorial : ℝ) / 4 * (t ^ (2 - 1) • F t) =
          (k.factorial * (t ^ (2 * k) * Real.exp ((t ^ 2)⁻¹) ^ 2)) * (t ^ 5)⁻¹ := by
        simp only [F, smul_eq_mul]
        field_simp
        norm_num
        ring
      rw [e6]
      exact le_mul_of_one_le_left (by positivity) e5
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at H3
  norm_num at H3

noncomputable def B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ

lemma B_apply (a : ℝ) (z : ℂ) : B a z = a • z := rfl

lemma aesm_f : AEStronglyMeasurable f volume := by
  have : Measurable f := by unfold f p; fun_prop
  exact this.aestronglyMeasurable

lemma locInt_f : LocallyIntegrableOn f (disc : Set Plane) volume := by
  apply LocallyIntegrable.locallyIntegrableOn
  exact (locallyIntegrable_const (1 : ℝ)).mono aesm_f
    (Filter.Eventually.of_forall fun x => by simp [norm_f])

noncomputable def T : 𝓓(disc, ℝ) →L[ℝ] ℂ := integralAgainstBilinCLM B volume f

lemma T_apply (φ : 𝓓(disc, ℝ)) : T φ = ∫ x, φ x • f x :=
  integralAgainstBilinCLM_eq_integral locInt_f

noncomputable def S : 𝓓(disc, ℝ) →L[ℝ] ℂ :=
  -(T.comp (TestFunction.lineDerivCLM ℝ (e 0))) -
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (T.comp (TestFunction.lineDerivCLM ℝ (e 1)))

noncomputable def u : 𝓓'(disc, ℂ) := S

lemma lineDeriv_apply (φ : 𝓓(disc, ℝ)) (v x : Plane) :
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(disc, ℝ)) x = fderiv ℝ φ x v := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

lemma u_apply (φ : 𝓓(disc, ℝ)) : u φ =
    -(∫ x, fderiv ℝ φ x (e 0) • f x) - Complex.I * ∫ x, fderiv ℝ φ x (e 1) • f x := by
  have h : u φ = -(T (TestFunction.lineDerivCLM ℝ (e 0) φ)) -
    Complex.I * T (TestFunction.lineDerivCLM ℝ (e 1) φ) := rfl
  rw [h, T_apply, T_apply]
  simp only [lineDeriv_apply]

lemma int_of_contOn (φ : 𝓓(disc, ℝ)) (h0 : (0 : Plane) ∉ tsupport φ) {h : Plane → ℂ}
    (hh : ∀ x : Plane, x ≠ 0 → ContinuousAt h x) : Integrable (fun x => φ x • h x) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  · refine ContinuousOn.integrableOn_compact φ.hasCompactSupport ?_
    refine φ.continuous.continuousOn.smul fun x hx => ?_
    exact (hh x (fun h => h0 (h ▸ hx))).continuousWithinAt
  · intro x hx
    apply subset_tsupport
    intro h; apply hx; simp [h]

lemma ibp (φ : 𝓓(disc, ℝ)) (h0 : (0 : Plane) ∉ tsupport φ) (i : Fin 2) :
    ∫ x, φ x • D i x = -∫ x, fderiv ℝ φ x (e i) • f x := by
  have hne : ∀ x ∈ tsupport φ, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have key : ∀ x, φ x • D i x = B (φ x) (fderiv ℝ f x (e i)) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [B_apply, fderiv_f i (hne x hx)]
    · rw [B_apply, image_eq_zero_of_notMem_tsupport hx]; simp
  have hi : Integrable (fun x => B (φ x) (fderiv ℝ f x (e i))) := by
    simp only [← key]
    exact int_of_contOn φ h0 fun x hx => (contDiffAt_D i hx).continuousAt
  have := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (f := φ) (g := f)
    (v := e i) (B := B) ?_ hi ?_ ?_ ?_
  · simp only [key]
    exact this
  · have := TestFunction.integrable_bilin B locInt_f (TestFunction.lineDerivCLM ℝ (e i) φ : 𝓓(disc, ℝ))
    simpa only [lineDeriv_apply] using this
  · exact TestFunction.integrable_bilin B locInt_f φ
  · exact fun x _ => (φ.contDiff.differentiable (by simp)) x
  · exact fun x hx => (contDiffAt_f (hne x hx)).differentiableAt (by simp)

lemma smoothOff : IsSmoothOffOrigin u g := by
  refine ⟨fun x hx => (contDiffAt_g hx.2).contDiffWithinAt, fun φ h0 => ?_⟩
  have hz : ∀ x, x ∉ ball (0 : Plane) 1 \ {0} → φ x • g x = 0 := by
    intro x hx
    suffices h : x ∉ tsupport φ by rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
    intro h
    exact hx ⟨φ.tsupport_subset h, fun h' => h0 (by rw [← (h' : x = 0)]; exact h)⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, u_apply, ← ibp φ h0 0]
  have h1 : Complex.I * ∫ x, fderiv ℝ φ x (e 1) • f x = -(Complex.I * ∫ x, φ x • D 1 x) := by
    rw [ibp φ h0 1]; ring
  rw [h1, sub_neg_eq_add, ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, Complex.real_smul]; ring
  · exact int_of_contOn φ h0 fun x hx => (contDiffAt_D 0 hx).continuousAt
  · exact (int_of_contOn φ h0 fun x hx => (contDiffAt_D 1 hx).continuousAt).const_mul _

lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

lemma sob (N : ℕ) (hN : 0 < N) (φ : 𝓓(disc, ℝ)) :
    √(∫ x : Plane, ‖fderiv ℝ φ x‖ ^ 2) ≤ sobolevNorm N φ := by
  unfold sobolevNorm
  apply Real.sqrt_le_sqrt
  have h : ∫ x : Plane, ‖fderiv ℝ φ x‖ ^ 2 = ∫ x : Plane, ‖iteratedFDeriv ℝ 1 φ x‖ ^ 2 := by
    simp only [norm_iteratedFDeriv_one]
  rw [h]
  exact Finset.single_le_sum (f := fun j => ∫ x : Plane, ‖iteratedFDeriv ℝ j φ x‖ ^ 2)
    (fun j _ => integral_nonneg fun x => by positivity) (Finset.mem_range.2 (by omega))

lemma bound1 (φ : 𝓓(disc, ℝ)) (i : Fin 2) :
    ‖∫ x, fderiv ℝ φ x (e i) • f x‖ ≤
      √(volume.real (ball (0 : Plane) 1)) * √(∫ x : Plane, ‖fderiv ℝ φ x‖ ^ 2) := by
  have hc : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ φ) := φ.hasCompactSupport.fderiv ℝ
  have hz : ∀ x, x ∉ ball (0 : Plane) 1 → fderiv ℝ φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
  have hL : MemLp (fderiv ℝ φ) (ENNReal.ofReal 2) (volume.restrict (ball (0 : Plane) 1)) :=
    (hc.memLp_of_hasCompactSupport hs).restrict _
  have h1 : MemLp (fun _ : Plane => (1 : ℝ))
      (ENNReal.ofReal 2) (volume.restrict (ball (0 : Plane) 1)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) 1)) :=
      ⟨by simp⟩
    exact memLp_const 1
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg (fderiv ℝ φ x)) h1 hL.norm
  have e1 : ∫ x in ball (0 : Plane) 1, ‖fderiv ℝ φ x‖ ^ (2 : ℝ) = ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
    simp only [Real.rpow_two]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]
  rw [e1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] at key
  refine le_trans ?_ key
  have e2 : ∫ x, fderiv ℝ φ x (e i) • f x =
      ∫ x in ball (0 : Plane) 1, fderiv ℝ φ x (e i) • f x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hz x hx]).symm
  rw [e2]
  refine norm_integral_le_of_norm_le ((hc.norm.integrable_of_hasCompactSupport hs.norm).integrableOn) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_smul, norm_f, mul_one]
  simpa [norm_e] using (fderiv ℝ φ x).le_opNorm (e i)

lemma memNeg (N : ℕ) (hN : 0 < N) : MemNegSobolev N u := by
  refine ⟨2 * √(volume.real (ball (0 : Plane) 1)), fun φ => ?_⟩
  rw [u_apply]
  have h0 := bound1 φ 0
  have h1 := bound1 φ 1
  have h2 := mul_le_mul_of_nonneg_left (sob N hN φ) (Real.sqrt_nonneg (volume.real (ball (0 : Plane) 1)))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
  linarith

end OMA.P_mo_457020_c2

open OMA.P_mo_457020_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_457020_c2.main := by
  rintro N hN r hr hr1 ⟨k, hk⟩
  exact not_int k hr hr1 (hk u g (memNeg N hN) smoothOff)
