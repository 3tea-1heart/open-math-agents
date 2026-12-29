import OMAStatements.S_mo_125500_c2

namespace OMA.P_mo_125500_c2

open MeasureTheory ProbabilityTheory Real
open OMA.S_mo_125500_c2

/-- The law of the length of a Gaussian vector as an image of the standard Gaussian measure. -/
lemma chi_eq (k : ℕ) (m : Fin k → ℝ) : noncentralChi k m =
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map fun x => ‖x + WithLp.toLp 2 m‖ := by
  have h1 : (Measure.pi fun i => gaussianReal (m i) 1) =
      (Measure.pi fun _ : Fin k => gaussianReal 0 1).map fun x i => x i + m i := by
    rw [Measure.pi_map_pi (f := fun i (y : ℝ) => y + m i) (fun i => by fun_prop)]
    congr 1
    funext i
    rw [gaussianReal_map_add_const, zero_add]
  rw [noncentralChi, h1, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [EuclideanSpace.norm_eq]

lemma chi_rot (k : ℕ) (m m' : Fin k → ℝ) (h : √(∑ i, m i ^ 2) = √(∑ i, m' i ^ 2)) :
    noncentralChi k m = noncentralChi k m' := by
  rw [chi_eq, chi_eq]
  set v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 m
  set w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 m'
  have hn : ‖v‖ = ‖w‖ := by simpa [v, w, EuclideanSpace.norm_eq] using h
  have hr := Submodule.reflection_sub hn
  set U := (Submodule.span ℝ {v - w})ᗮ.reflection
  have e : (fun x => ‖x + v‖) = (fun x => ‖x + w‖) ∘ U := by
    funext x
    simp only [Function.comp]
    rw [← hr, ← map_add, LinearIsometryEquiv.norm_map]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map U]

/-- A product over `Fin 3` as an image of an iterated product. -/
lemma pi_three (a b c : Measure ℝ) [SigmaFinite a] [SigmaFinite b] [SigmaFinite c] :
    Measure.pi ![a, b, c] =
      (a.prod (b.prod c)).map fun p => ![p.1, p.2.1, p.2.2] := by
  have : ∀ i, SigmaFinite ((![a, b, c] : Fin 3 → Measure ℝ) i) := by
    intro i; fin_cases i <;> simpa
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) ⁻¹' (Set.univ.pi s) =
      s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext p
    simp [Fin.forall_fin_succ]
  rw [this, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  change _ = a (s 0) * b (s 1) * c (s 2)
  rw [mul_assoc]

lemma lint_gauss (μ : ℝ) (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f x ∂(gaussianReal μ 1) =
      ∫⁻ x, ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(x - μ) ^ 2 / 2)) * f x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  simp [gaussianPDF_def, gaussianPDFReal]

/-- The two centred coordinates, in polar coordinates. -/
lemma two_coord (H : ℝ → ENNReal) (hH : Measurable H) :
    ∫⁻ p, H (p.1 ^ 2 + p.2 ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (r * exp (-r ^ 2 / 2)) * H (r ^ 2) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have key : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioi (0 : ℝ) → ENNReal.ofReal p.1 •
      (((fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) *
        fun p : ℝ × ℝ => H (p.1 ^ 2 + p.2 ^ 2)) (polarCoord.symm p)) =
      ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (p.1 * exp (-p.1 ^ 2 / 2)) * H (p.1 ^ 2)) := by
    intro p hp
    have hp : 0 < p.1 := hp
    have e1 : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      have := sin_sq_add_cos_sq p.2
      linear_combination p.1 ^ 2 * this
    simp only [Pi.mul_apply, polarCoord_symm_apply, e1, gaussianPDF_def, gaussianPDFReal,
      smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * π)⁻¹),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have e2 : exp (-p.1 ^ 2 / 2) = exp (-(p.1 * cos p.2) ^ 2 / 2) *
        exp (-(p.1 * sin p.2) ^ 2 / 2) := by
      rw [← exp_add]; congr 1; linear_combination (1 / 2) * e1
    have e3 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, mul_self_sqrt (by positivity)]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [e2, ← e3]; ring
  have h2 : ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-π) π))), p.1 ∈ Set.Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact hp.1
  rw [lintegral_congr_ae (h2.mono key), lintegral_const_mul _ (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm, mul_assoc, ← ENNReal.ofReal_mul (by
    have := pi_pos; linarith), sub_neg_eq_add, ← two_mul, mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, mul_one]

/-- The substitution `R = √(a ^ 2 + r ^ 2)`. -/
lemma subst_sqrt (a : ℝ) (K : ℝ → ENNReal) :
    ∫⁻ r in Set.Ioi 0, ENNReal.ofReal r * K √(a ^ 2 + r ^ 2) =
      ∫⁻ R in Set.Ioi |a|, ENNReal.ofReal R * K R := by
  have him : (fun r : ℝ => √(a ^ 2 + r ^ 2)) '' Set.Ioi 0 = Set.Ioi |a| := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    · intro hy
      have h0 : 0 < y := (abs_nonneg a).trans_lt hy
      have h1 : 0 < y ^ 2 - a ^ 2 := by
        have := sq_lt_sq' (by linarith [abs_nonneg a]) hy
        rw [sq_abs] at this; linarith
      refine ⟨√(y ^ 2 - a ^ 2), sqrt_pos.2 h1, ?_⟩
      rw [sq_sqrt h1.le, add_sub_cancel, sqrt_sq h0.le]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun r => r / √(a ^ 2 + r ^ 2))]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    have h : 0 < √(a ^ 2 + r ^ 2) := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity),
      div_mul_cancel₀ _ h.ne']
  · intro r hr
    have hr : 0 < r := hr
    have h := (((hasDerivAt_id r).pow 2).const_add (a ^ 2)).sqrt (by simp; positivity)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp
    field_simp
  · intro r hr s hs h
    have hr : 0 < r := hr
    have hs : 0 < s := hs
    have h := (sqrt_inj (by positivity) (by positivity)).1 h
    exact (sq_eq_sq₀ hr.le hs.le).1 (by linarith)

lemma exp_int (l R : ℝ) (hl : 0 < l) (hR : 0 < R) :
    ∫⁻ a in Set.Ioo (-R) R, ENNReal.ofReal (exp (l * a)) =
      ENNReal.ofReal (2 * sinh (l * R) / l) := by
  have h : ∫ a in (-R)..R, exp (l * a) = 2 * sinh (l * R) / l := by
    rw [intervalIntegral.integral_comp_mul_left _ hl.ne', integral_exp, sinh_eq]
    simp; field_simp
  rw [← h, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  · exact Filter.Eventually.of_forall fun a => (exp_pos _).le

/-- Integrals against the noncentral chi law with mean vector `(l, 0, 0)`. -/
lemma lint_chi (l : ℝ) (hl : 0 < l) (G : ℝ → ENNReal) (hG : Measurable G) :
    ∫⁻ r, G r ∂(noncentralChi 3 ![l, 0, 0]) =
      ∫⁻ R in Set.Ioi 0, ENNReal.ofReal ((√(2 * π))⁻¹ * R * exp (-(R ^ 2 + l ^ 2) / 2) *
        (2 * sinh (l * R) / l)) * G R := by
  have h0 : (fun i => gaussianReal ((![l, 0, 0] : Fin 3 → ℝ) i) 1) =
      ![gaussianReal l 1, gaussianReal 0 1, gaussianReal 0 1] := by
    funext i; fin_cases i <;> rfl
  have hm : Measurable fun p : ℝ × ℝ × ℝ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [noncentralChi, h0, pi_three, lintegral_map hG (by fun_prop),
    lintegral_map (by fun_prop) hm, lintegral_prod _ (by
      apply Measurable.aemeasurable
      exact (hG.comp (by fun_prop : Measurable fun x : Fin 3 → ℝ => √(∑ i, x i ^ 2))).comp hm)]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : ∀ a : ℝ, ∫⁻ p : ℝ × ℝ, G √(a ^ 2 + p.1 ^ 2 + p.2 ^ 2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ R in Set.Ioi |a|, ENNReal.ofReal R *
        (ENNReal.ofReal (exp (-(R ^ 2 - a ^ 2) / 2)) * G R) := by
    intro a
    have := two_coord (fun s => G √(a ^ 2 + s)) (by fun_prop)
    simp only [← add_assoc] at this
    rw [this, ← subst_sqrt a (fun R => ENNReal.ofReal (exp (-(R ^ 2 - a ^ 2) / 2)) * G R)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [sq_sqrt (by positivity), ENNReal.ofReal_mul hr.le, mul_assoc]
    congr 5
    ring
  simp only [h1]
  -- everything as an integral over the plane
  set F : ℝ → ℝ → ENNReal := fun a R => ({p : ℝ × ℝ | |p.1| < p.2}.indicator
    (fun p => ENNReal.ofReal ((√(2 * π))⁻¹ * p.2 * exp (-(p.2 ^ 2 + l ^ 2) / 2)) * G p.2 *
      ENNReal.ofReal (exp (l * p.1)))) (a, R) with hF
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hFm : Measurable (Function.uncurry F) := by
    have : Measurable ({p : ℝ × ℝ | |p.1| < p.2}.indicator
      (fun p => ENNReal.ofReal ((√(2 * π))⁻¹ * p.2 * exp (-(p.2 ^ 2 + l ^ 2) / 2)) * G p.2 *
        ENNReal.ofReal (exp (l * p.1)))) := Measurable.indicator (by fun_prop) hS
    exact this
  have h2 : ∀ a : ℝ, ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(a - l) ^ 2 / 2)) *
      ∫⁻ R in Set.Ioi |a|, ENNReal.ofReal R *
        (ENNReal.ofReal (exp (-(R ^ 2 - a ^ 2) / 2)) * G R) = ∫⁻ R, F a R := by
    intro a
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun R => ?_
    by_cases hR : |a| < R
    · have hR0 : 0 < R := (abs_nonneg a).trans_lt hR
      rw [Set.indicator_of_mem (by exact hR), hF]
      simp only
      rw [Set.indicator_of_mem (by exact hR)]
      simp only
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have : exp (-(a - l) ^ 2 / 2) * exp (-(R ^ 2 - a ^ 2) / 2) =
          exp (-(R ^ 2 + l ^ 2) / 2) * exp (l * a) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination (√(2 * π))⁻¹ * R * this
    · rw [Set.indicator_of_notMem (by exact hR), hF]
      simp only
      rw [Set.indicator_of_notMem (by exact hR)]
  rw [lint_gauss l _ (by
    have : ∀ a : ℝ, ∫⁻ R in Set.Ioi |a|, ENNReal.ofReal R *
        (ENNReal.ofReal (exp (-(R ^ 2 - a ^ 2) / 2)) * G R) =
        ∫⁻ p : ℝ × ℝ, G √(a ^ 2 + p.1 ^ 2 + p.2 ^ 2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun a => (h1 a).symm
    simp only [this]
    exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ × ℝ =>
      G √(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) (by fun_prop))]
  simp only [h2]
  rw [lintegral_lintegral_swap hFm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun R => ?_
  by_cases hR : 0 < R
  · rw [Set.indicator_of_mem (by exact hR)]
    have h3 : ∀ a, F a R = (Set.Ioo (-R) R).indicator (fun a =>
        ENNReal.ofReal ((√(2 * π))⁻¹ * R * exp (-(R ^ 2 + l ^ 2) / 2)) * G R *
          ENNReal.ofReal (exp (l * a))) a := by
      intro a
      simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
    simp only [h3]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop),
      exp_int l R hl hR, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  · rw [Set.indicator_of_notMem (by exact hR)]
    have h3 : ∀ a, F a R = 0 := by
      intro a
      have h : ¬ |a| < R := fun h => hR ((abs_nonneg a).trans_lt h)
      simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq, if_neg h]
    simp [h3]

/-- The substitution `R = 2 x`. -/
lemma subst_two (K : ℝ → ENNReal) :
    ∫⁻ R in Set.Ioi 0, K R = ∫⁻ x in Set.Ioi 0, ENNReal.ofReal 2 * K (2 * x) := by
  have him : (fun x : ℝ => 2 * x) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨by rintro ⟨x, hx, rfl⟩; positivity, fun hy => ⟨y / 2, by positivity, by ring⟩⟩
  conv_lhs => rw [← him]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun _ => 2)]
  · simp
  · intro x _
    simpa using ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt
  · intro x _ y _ h
    simpa using h

end OMA.P_mo_125500_c2

open MeasureTheory ProbabilityTheory Real OMA.S_mo_125500_c2 OMA.P_mo_125500_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_125500_c2.main := by
  intro l hl m hm
  have hrot : noncentralChi 3 m = noncentralChi 3 ![l, 0, 0] := by
    apply chi_rot
    rw [hm]
    simp [Fin.sum_univ_three, sqrt_sq hl.le]
  rw [hrot]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lint_chi l hl _ (by fun_prop), subst_two, nu,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel_left₀ x two_ne_zero]
  congr 2
  have e1 : exp (-((2 * x) ^ 2 + l ^ 2) / 2) = exp (-(1 / 2) * l ^ 2) * exp (-2 * x ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : l * (2 * x) = 2 * l * x := by ring
  have e3 : (√(2 * π))⁻¹ * 2 = √2 / √π := by
    rw [sqrt_mul (by norm_num)]
    have := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    linarith
  rw [e1, e2]
  have : 4 * √2 / (l * √π) = 4 * (√2 / √π) / l := by field_simp
  rw [this, ← e3]
  ring
