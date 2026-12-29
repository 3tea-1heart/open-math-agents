import OMAStatements.S_mo_298082_c2
open MeasureTheory Filter Topology Set
namespace OMA.P_mo_298082_c2

lemma G0 {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Real.Gamma a := by
    have := Real.Gamma_pos_of_pos ha
    positivity
  have hi : Integrable (fun t : ℝ => t ^ (a - 1) * Real.exp (-(r * t))) (volume.restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    rw [h]; exact hpos.ne'
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have : 0 < t := ht
  positivity

lemma G1 {p b : ℝ} (hp : p < 1) (hb : 0 < b) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p - 2) * Real.exp (-(b / t))) =
      ENNReal.ofReal (b ^ (p - 1) * Real.Gamma (1 - p)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - p) (r := b) (by linarith) hb
  have h2 := integral_comp_rpow_Ioi (fun u : ℝ => u ^ (1 - p - 1) * Real.exp (-(b * u)))
    (p := -1) (by norm_num)
  have h3 : ∫ t in Ioi (0:ℝ), t ^ (p - 2) * Real.exp (-(b / t)) =
      b ^ (p - 1) * Real.Gamma (1 - p) := by
    rw [h] at h2
    have : (1 / b) ^ (1 - p) = b ^ (p - 1) := by
      rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring
    rw [← this, ← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [Real.rpow_neg_one, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← mul_assoc,
      ← Real.rpow_add ht, div_eq_mul_inv]
    congr 2; ring
  have hpos : 0 < b ^ (p - 1) * Real.Gamma (1 - p) := by
    have := Real.Gamma_pos_of_pos (show 0 < 1 - p by linarith)
    positivity
  have hi : Integrable (fun t : ℝ => t ^ (p - 2) * Real.exp (-(b / t))) (volume.restrict (Ioi 0)) := by
    apply Integrable.of_integral_ne_zero
    rw [h3]; exact hpos.ne'
  rw [← h3, ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have : 0 < t := ht
  positivity

lemma G2 {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ∫⁻ b in Ioc 0 a, ENNReal.ofReal (t⁻¹ * Real.exp (-(b / t))) =
      ENNReal.ofReal (1 - Real.exp (-(a / t))) := by
  have h : ∫ b in (0:ℝ)..a, t⁻¹ * Real.exp (-(b / t)) = 1 - Real.exp (-(a / t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => - Real.exp (-(b / t)))]
    · simp; ring
    · intro b _
      have := (((hasDerivAt_id b).div_const t).neg.exp).neg
      refine this.congr_deriv ?_
      simp; ring
    · apply Continuous.intervalIntegrable; fun_prop
  rw [← h, intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal]
  · have : Continuous fun b : ℝ => t⁻¹ * Real.exp (-(b / t)) := by fun_prop
    exact this.integrableOn_Ioc
  · exact Eventually.of_forall fun b => by positivity

lemma G3 {p a : ℝ} (hp0 : 0 < p) (hp : p < 1) (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p - 1) * (1 - Real.exp (-(a / t)))) =
      ENNReal.ofReal (a ^ p / p * Real.Gamma (1 - p)) := by
  have e1 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p - 1) * (1 - Real.exp (-(a / t)))) =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ b in Ioc 0 a, ENNReal.ofReal (t ^ (p - 2) * Real.exp (-(b / t))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [ENNReal.ofReal_mul (by positivity), ← G2 ha ht, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun b => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_neg_one t,
      ← Real.rpow_add ht]
    congr 3; ring
  rw [e1, lintegral_lintegral_swap (by
    apply Measurable.aemeasurable
    fun_prop)]
  have e2 : ∫⁻ b in Ioc 0 a, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p - 2) * Real.exp (-(b / t))) =
      ∫⁻ b in Ioc 0 a, ENNReal.ofReal (b ^ (p - 1) * Real.Gamma (1 - p)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun b hb => G1 hp hb.1
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 - p by linarith)
  rw [e2, ← ofReal_integral_eq_lintegral_ofReal, integral_mul_const,
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by linarith))]
  · simp [Real.zero_rpow hp0.ne']
  · apply Integrable.mul_const
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with b hb
    have := hb.1
    positivity

open Complex in
lemma G4 {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 - Real.cos (inner ℝ ξ y)) * Real.exp (-(t * ‖y‖ ^ 2))) =
    ENNReal.ofReal ((Real.pi / t) ^ ((d:ℝ) / 2) * (1 - Real.exp (-(‖ξ‖ ^ 2 / 4 / t)))) := by
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) ht
  have h2 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (t:ℂ)) (by simpa using ht) I ξ
  rw [finrank_euclideanSpace_fin] at h1 h2
  have hP : 0 < (Real.pi / t) ^ ((d:ℝ) / 2) := by positivity
  have i1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-t * ‖y‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [h1]; exact hP.ne'
  have hR : ((Real.pi : ℂ) / t) ^ ((d:ℂ) / 2) * cexp (I ^ 2 * ‖ξ‖ ^ 2 / (4 * t)) =
      (((Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2 / 4 / t)) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 2
    rw [I_sq]; field_simp
  rw [hR] at h2
  have i2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      cexp (-(t:ℂ) * ‖y‖ ^ 2 + I * (inner ℝ ξ y : ℝ))) := by
    apply Integrable.of_integral_ne_zero
    rw [h2]; norm_cast; positivity
  have hre : ∀ y : EuclideanSpace ℝ (Fin d),
      (cexp (-(t:ℂ) * ‖y‖ ^ 2 + I * (inner ℝ ξ y : ℝ))).re =
        Real.exp (-t * ‖y‖ ^ 2) * Real.cos (inner ℝ ξ y) := by
    intro y
    rw [Complex.exp_re]
    congr 2 <;> simp [← Complex.ofReal_pow]
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re] at h3
  have h4 : ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-t * ‖y‖ ^ 2) * Real.cos (inner ℝ ξ y) =
      (Real.pi / t) ^ ((d:ℝ) / 2) * Real.exp (-(‖ξ‖ ^ 2 / 4 / t)) := by
    rw [← h3]
    simp_rw [← hre]
    exact (integral_re i2)
  have i3 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-t * ‖y‖ ^ 2) * Real.cos (inner ℝ ξ y)) := by
    simp_rw [← hre]; exact i2.re
  have h5 : ∫ y : EuclideanSpace ℝ (Fin d),
      (1 - Real.cos (inner ℝ ξ y)) * Real.exp (-(t * ‖y‖ ^ 2)) =
      (Real.pi / t) ^ ((d:ℝ) / 2) * (1 - Real.exp (-(‖ξ‖ ^ 2 / 4 / t))) := by
    rw [mul_sub, mul_one, ← h4, ← h1, ← integral_sub i1 i3]
    congr 1; ext y; rw [neg_mul]; ring
  rw [← h5, ofReal_integral_eq_lintegral_ofReal]
  · convert i1.sub i3 using 1
    ext y; simp only [Pi.sub_apply]; rw [neg_mul]; ring
  · exact Eventually.of_forall fun y =>
      mul_nonneg (by linarith [Real.cos_le_one (inner ℝ ξ y)]) (Real.exp_pos _).le

/-- the constant in the Levy-Khintchine type formula -/
noncomputable def J (d : ℕ) (α r : ℝ) : ℝ :=
  Real.pi ^ ((d:ℝ) / 2) * ((r ^ 2 / 4) ^ (α / 2) / (α / 2) * Real.Gamma (1 - α / 2)) /
    Real.Gamma (((d:ℝ) + α) / 2)

lemma lint_J {d : ℕ} {α : ℝ} (hd : 1 ≤ d) (h0 : 0 < α) (h2 : α < 2)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α))) =
    ENNReal.ofReal (J d α ‖ξ‖) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : 0 < ((d:ℝ) + α) / 2 := by positivity
  have hG := Real.Gamma_pos_of_pos hs
  have hc : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ 1 - Real.cos (inner ℝ ξ y) := fun y => by
    linarith [Real.cos_le_one (inner ℝ ξ y)]
  have e0 : ∀ᵐ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α))) =
      ENNReal.ofReal (Real.Gamma (((d:ℝ) + α) / 2))⁻¹ * ∫⁻ t in Ioi (0:ℝ),
        ENNReal.ofReal (t ^ (((d:ℝ) + α) / 2 - 1) *
          ((1 - Real.cos (inner ℝ ξ y)) * Real.exp (-(t * ‖y‖ ^ 2)))) := by
    have : ∀ᵐ y : EuclideanSpace ℝ (Fin d), y ≠ 0 := by
      simp [ae_iff]
    filter_upwards [this] with y hy
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h := G0 hs (show 0 < ‖y‖ ^ 2 by positivity)
    have : ∀ t : ℝ, ENNReal.ofReal (t ^ (((d:ℝ) + α) / 2 - 1) *
          ((1 - Real.cos (inner ℝ ξ y)) * Real.exp (-(t * ‖y‖ ^ 2)))) =
        ENNReal.ofReal (1 - Real.cos (inner ℝ ξ y)) *
        ENNReal.ofReal (t ^ (((d:ℝ) + α) / 2 - 1) * Real.exp (-(‖y‖ ^ 2 * t))) := by
      intro t
      rw [← ENNReal.ofReal_mul (hc y)]
      congr 1; rw [mul_comm t]; ring
    simp_rw [this]
    rw [lintegral_const_mul _ (by fun_prop), h, ← ENNReal.ofReal_mul (hc y),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (1 / ‖y‖ ^ 2) ^ (((d:ℝ) + α) / 2) = ‖y‖ ^ (-((d:ℝ) + α)) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
        ← Real.rpow_neg hy.le]
      congr 1; push_cast; ring
    rw [this]; field_simp
  rw [lintegral_congr_ae e0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      fun_prop)]
  have e1 : ∫⁻ t in Ioi (0:ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (t ^ (((d:ℝ) + α) / 2 - 1) *
          ((1 - Real.cos (inner ℝ ξ y)) * Real.exp (-(t * ‖y‖ ^ 2)))) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.pi ^ ((d:ℝ) / 2)) *
        ENNReal.ofReal (t ^ (α / 2 - 1) * (1 - Real.exp (-(‖ξ‖ ^ 2 / 4 / t)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ t ^ (((d:ℝ) + α) / 2 - 1) by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, G4 ξ ht,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv (Real.pi ^ ((d:ℝ) / 2)), ← Real.rpow_neg ht.le]
    have : t ^ (α / 2 - 1) = t ^ (((d:ℝ) + α) / 2 - 1) * t ^ (-((d:ℝ) / 2)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [this]; ring
  rw [e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    G3 (by linarith) (by linarith) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), J]
  congr 1; field_simp

section asym
variable {d : ℕ} {α : ℝ}

/-- outside of the unit cube -/
def Out (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∃ i, 1 / 2 < |y i|}
/-- the unit cube -/
def Cu (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, |y i| ≤ 1 / 2}

lemma Cu_compl : (Cu d)ᶜ = Out d := by
  ext y; simp [Cu, Out]

lemma meas_Cu : MeasurableSet (Cu d) := by
  have : IsClosed (Cu d) := by
    simp only [Cu, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  exact this.measurableSet

lemma meas_Out : MeasurableSet (Out d) := by rw [← Cu_compl]; exact meas_Cu.compl

lemma int_Out (h0 : 0 < α) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-((d:ℝ) + α))) (Out d) := by
  have hi := (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
    (r := (d:ℝ) + α) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul
      ((3:ℝ) ^ ((d:ℝ) + α))
  refine Integrable.mono' hi.integrableOn (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict meas_Out] with y hy
  obtain ⟨i, hi⟩ := hy
  have h1 : 1 / 2 < ‖y‖ := lt_of_lt_of_le hi (by simpa using PiLp.norm_apply_le y i)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by positivity),
    ← Real.inv_rpow (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma int_cos (hd : 1 ≤ d) (h0 : 0 < α) (h2 : α < 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      (1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α))) := by
  have h := lint_J hd h0 h2 ξ
  refine (lintegral_ofReal_ne_top_iff_integrable
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_).mp (by rw [h]; exact ENNReal.ofReal_ne_top)
  exact Eventually.of_forall fun y =>
    mul_nonneg (by linarith [Real.cos_le_one (inner ℝ ξ y)]) (by positivity)

lemma J_nonneg (h0 : 0 < α) (h2 : α < 2) (r : ℝ) : 0 ≤ J d α r := by
  have h1 := Real.Gamma_pos_of_pos (show 0 < ((d:ℝ) + α) / 2 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  unfold J; positivity

lemma integral_J (hd : 1 ≤ d) (h0 : 0 < α) (h2 : α < 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      (1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α)) = J d α ‖ξ‖ := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (Measurable.aestronglyMeasurable (by fun_prop)),
    lint_J hd h0 h2, ENNReal.toReal_ofReal (J_nonneg h0 h2 _)]
  exact Eventually.of_forall fun y =>
    mul_nonneg (by linarith [Real.cos_le_one (inner ℝ ξ y)]) (by positivity)

/-- the frequency `2 π k` -/
noncomputable def fr (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (k i : ℝ)

lemma tendsto_fr : Tendsto (fr (d := d)) cofinite (cocompact _) := by
  have h1 : Tendsto (fun k : Fin d → ℤ => fun i => (k i : ℝ)) cofinite (cocompact (Fin d → ℝ)) := by
    rw [← Filter.coprodᵢ_cofinite, ← Filter.coprodᵢ_cocompact]
    exact Filter.Tendsto.pi_map_coprodᵢ fun i => Int.tendsto_coe_cofinite
  have h2 := (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  exact h2.comp h1

lemma tendsto_cos (h0 : 0 < α) :
    Tendsto (fun k : Fin d → ℤ => ∫ y in Out d,
      Real.cos (inner ℝ ((2 * Real.pi) • fr k) y) * ‖y‖ ^ (-((d:ℝ) + α))) cofinite (𝓝 0) := by
  have h := (tendsto_integral_exp_inner_smul_cocompact (V := EuclideanSpace ℝ (Fin d))
    ((Out d).indicator fun y => ((‖y‖ ^ (-((d:ℝ) + α)) : ℝ) : ℂ))).comp (tendsto_fr (d := d))
  have h3 := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply]
  have e : ∀ y : EuclideanSpace ℝ (Fin d), (Real.fourierChar (-(inner ℝ y (fr k)))) •
      ((Out d).indicator (fun y => ((‖y‖ ^ (-((d:ℝ) + α)) : ℝ) : ℂ)) y) =
      (Out d).indicator (fun y => (Real.fourierChar (-(inner ℝ y (fr k)))) •
        ((‖y‖ ^ (-((d:ℝ) + α)) : ℝ) : ℂ)) y := by
    intro y
    by_cases hy : y ∈ Out d <;> simp [hy]
  simp_rw [e]
  rw [integral_indicator meas_Out]
  have hi : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) =>
      (Real.fourierChar (-(inner ℝ y (fr k)))) • ((‖y‖ ^ (-((d:ℝ) + α)) : ℝ) : ℂ)) (Out d) := by
    refine Integrable.mono' (int_Out h0) ?_ ?_
    · apply AEStronglyMeasurable.smul
      · apply Continuous.aestronglyMeasurable
        exact continuous_subtype_val.comp <| Real.continuous_fourierChar.comp (show Continuous fun y : EuclideanSpace ℝ (Fin d) =>
          -(inner ℝ y (fr k)) from (continuous_id.inner continuous_const).neg)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun y => ?_
      rw [Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (integral_re hi).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [RCLike.re_eq_complex_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [inner_smul_left, real_inner_comm, mul_neg, Real.cos_neg]; simp

/-- the eigenvalue, written on the cube -/
noncomputable def lamE (α : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∫ y in Cu d, (2 * Real.cos (inner ℝ ((2 * Real.pi) • fr k) y) - 2) * ‖y‖ ^ (-((d:ℝ) + α))

lemma lamE_eq (hd : 1 ≤ d) (h0 : 0 < α) (h2 : α < 2) (k : Fin d → ℤ) :
    lamE α k = -2 * J d α ‖(2 * Real.pi) • fr k‖ +
      2 * (∫ y in Out d, ‖y‖ ^ (-((d:ℝ) + α))) -
      2 * ∫ y in Out d, Real.cos (inner ℝ ((2 * Real.pi) • fr k) y) * ‖y‖ ^ (-((d:ℝ) + α)) := by
  set ξ := (2 * Real.pi) • fr k
  have hi := int_cos hd h0 h2 ξ
  have h := integral_add_compl (meas_Cu (d := d)) hi
  rw [integral_J hd h0 h2, Cu_compl] at h
  have hO := int_Out (d := d) h0
  have hc : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) =>
      Real.cos (inner ℝ ξ y) * ‖y‖ ^ (-((d:ℝ) + α))) (Out d) := by
    have := hO.sub hi.integrableOn
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have h3 : ∫ y in Out d, (1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α)) =
      (∫ y in Out d, ‖y‖ ^ (-((d:ℝ) + α))) -
        ∫ y in Out d, Real.cos (inner ℝ ξ y) * ‖y‖ ^ (-((d:ℝ) + α)) := by
    rw [← integral_sub hO hc]
    congr 1; ext y; ring
  have h4 : lamE α k = -2 * ∫ y in Cu d, (1 - Real.cos (inner ℝ ξ y)) * ‖y‖ ^ (-((d:ℝ) + α)) := by
    rw [lamE, ← integral_const_mul]
    congr 1; ext y; ring
  rw [h4]; rw [h3] at h; linarith

lemma shift_pos (hd : 1 ≤ d) (h0 : 0 < α) :
    0 < ∫ y in Out d, ‖y‖ ^ (-((d:ℝ) + α)) := by
  have hop : IsOpen (Out d) := by
    simp only [Out, ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (by fun_prop)
  have hne : (Out d).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ⟨0, hd⟩, ?_⟩
    norm_num
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => by positivity) (int_Out h0)]
  have : Function.support (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ (-((d:ℝ) + α))) ∩ Out d =
      Out d := by
    apply inter_eq_right.mpr
    rintro y ⟨i, hi⟩
    have h1 : 1 / 2 < ‖y‖ := lt_of_lt_of_le hi (by simpa using PiLp.norm_apply_le y i)
    have : 0 < ‖y‖ := by linarith
    simp only [Function.mem_support]; positivity
  rw [this]
  exact hop.measure_pos _ hne

lemma asym (hd : 1 ≤ d) (h0 : 0 < α) (h2 : α < 2) :
    Tendsto (fun k : Fin d → ℤ => lamE α k + OMA.S_mo_298082_c2.growthConst d α *
      √(∑ i, (k i : ℝ) ^ 2) ^ α) cofinite (𝓝 (OMA.S_mo_298082_c2.shiftConst d α)) := by
  have h := ((tendsto_cos (d := d) h0).const_mul 2).const_sub
    (2 * (∫ y in Out d, ‖y‖ ^ (-((d:ℝ) + α))))
  rw [mul_zero, sub_zero] at h
  refine h.congr fun k => ?_
  rw [lamE_eq hd h0 h2]
  have hn : ‖(2 * Real.pi) • fr k‖ = 2 * Real.pi * √(∑ i, (k i : ℝ) ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.norm_eq]
    simp [fr]
  have hJ : 2 * J d α ‖(2 * Real.pi) • fr k‖ =
      OMA.S_mo_298082_c2.growthConst d α * √(∑ i, (k i : ℝ) ^ 2) ^ α := by
    rw [hn, J, OMA.S_mo_298082_c2.growthConst]
    set r := √(∑ i, (k i : ℝ) ^ 2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have e : ((2 * Real.pi * r) ^ 2 / 4) ^ (α / 2) = Real.pi ^ α * r ^ α := by
      rw [show (2 * Real.pi * r) ^ 2 / 4 = (Real.pi * r) ^ (2:ℝ) by norm_cast; ring,
        ← Real.rpow_mul (by positivity), ← Real.mul_rpow Real.pi_pos.le hr]
      congr 1; ring
    rw [e, Real.rpow_add Real.pi_pos]
    have := (Real.Gamma_pos_of_pos (show 0 < ((d:ℝ) + α) / 2 by positivity)).ne'
    field_simp; ring
  linarith

end asym
section torus
variable {d : ℕ} {α : ℝ}
open OMA.S_mo_298082_c2

/-- the covering map -/
def proj (v : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => (v i : UnitAddCircle)

lemma cont_proj : Continuous (proj (d := d)) := by
  unfold proj
  exact continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

lemma quot_proj : Topology.IsQuotientMap (proj (d := d)) :=
  (IsOpenQuotientMap.piMap (fun _ : Fin d => QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1:ℝ)))).isQuotientMap

lemma exists_rep (x : UnitAddTorus (Fin d)) : ∃ v : Fin d → ℝ, (∀ i, |v i| ≤ 1 / 2) ∧ proj v = x := by
  have : ∀ c : UnitAddCircle, ∃ r : ℝ, |r| ≤ 1 / 2 ∧ (r : UnitAddCircle) = c := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H w =>
      refine ⟨w - round w, abs_sub_round w, ?_⟩
      rw [AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round w, by simp⟩
  choose r hr hr2 using this
  exact ⟨fun i => r (x i), fun i => hr _, funext fun i => hr2 _⟩

lemma mp_proj : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) => proj (WithLp.ofLp y))
    (volume.restrict (Cu d)) volume := by
  have a : MeasurePreserving (proj (d := d))
      (volume.restrict (univ.pi fun _ => Ioc (-1/2:ℝ) (-1/2+1))) volume := by
    have := measurePreserving_pi (fun _ : Fin d => volume.restrict (Ioc (-1/2:ℝ) (-1/2+1)))
      (fun _ => (volume : Measure UnitAddCircle))
      (fun i => AddCircle.measurePreserving_mk 1 (-1/2))
    rwa [← Measure.restrict_pi_pi] at this
  have b : (volume : Measure (Fin d → ℝ)).restrict (univ.pi fun _ => Ioc (-1/2:ℝ) (-1/2+1)) =
      volume.restrict (Icc (fun _ => (-1/2:ℝ)) (fun _ => (-1/2+1:ℝ))) :=
    Measure.restrict_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ : Fin d => (-1/2:ℝ))
      (g := fun _ => (-1/2+1:ℝ)))
  rw [b] at a
  have c := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).restrict_preimage
    (s := Icc (fun _ => (-1/2:ℝ)) (fun _ => (-1/2+1:ℝ))) measurableSet_Icc
  have e : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Icc (fun _ => (-1/2:ℝ)) (fun _ => (-1/2+1:ℝ))) = Cu d := by
    ext y
    simp only [mem_preimage, mem_Icc, Pi.le_def, Cu, mem_ofPred_eq, abs_le, ← forall_and]
    refine forall_congr' fun i => ?_
    simp only [MeasurableEquiv.toLp_symm_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at c
  exact a.comp c

lemma cont_td : Continuous (fun y : UnitAddTorus (Fin d) => torusDist 0 y) := by
  unfold torusDist; fun_prop

lemma td_shift (x y : UnitAddTorus (Fin d)) : torusDist x (x + y) = torusDist 0 y := by
  simp [torusDist]

lemma td_nonneg (y : UnitAddTorus (Fin d)) : 0 ≤ torusDist 0 y := Real.sqrt_nonneg _

lemma norm_coe {r : ℝ} (hr : |r| ≤ 1 / 2) : ‖(r : UnitAddCircle)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hr)

lemma td_proj {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Cu d) :
    torusDist 0 (proj (WithLp.ofLp y)) = ‖y‖ := by
  rw [torusDist, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_comm, Pi.zero_apply, dist_zero_right, proj, norm_coe (hy i), Real.norm_eq_abs]

/-- the singular weight -/
noncomputable def wt (α : ℝ) (y : UnitAddTorus (Fin d)) : ℝ := torusDist 0 y ^ (-((d:ℝ) + α))

lemma wt_nonneg (y : UnitAddTorus (Fin d)) : 0 ≤ wt α y := Real.rpow_nonneg (td_nonneg y) _

lemma meas_wt : Measurable (wt (d := d) α) := by
  unfold wt; exact cont_td.measurable.pow_const _

lemma int_wt (hd : 1 ≤ d) (h2 : α < 2) :
    Integrable (fun y : UnitAddTorus (Fin d) => torusDist 0 y ^ 2 * wt α y) := by
  have hm : Measurable (fun y : UnitAddTorus (Fin d) => torusDist 0 y ^ 2 * wt α y) :=
    (cont_td.measurable.pow_const 2).mul meas_wt
  rw [← mp_proj.integrable_comp hm.aestronglyMeasurable]
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 * ‖y‖ ^ (-((d:ℝ) + α)))
      (Metric.ball 0 (d + 1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (d:ℝ) + α - 2)
      (by rwa [finrank_euclideanSpace_fin]) (by rw [finrank_euclideanSpace_fin]; linarith)
      (Eventually.of_forall fun y => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    rcases eq_or_ne y 0 with rfl | hy
    · simp; positivity
    · have : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [← Real.rpow_natCast, ← Real.rpow_add this]
      apply le_of_eq; congr 1; push_cast; ring
  have h3 : Cu d ⊆ Metric.ball 0 (d + 1) := by
    intro y hy
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    rw [Real.sqrt_lt' (by positivity)]
    have : ∑ i, ‖y i‖ ^ 2 ≤ ∑ i : Fin d, (1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hy i
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (y i)]
    simp at this
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine (h1.mono_set h3).congr ?_
  filter_upwards [self_mem_ae_restrict meas_Cu] with y hy
  simp only [Function.comp_apply, wt, td_proj hy]

lemma calc_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : F → ℂ} (hU : ContDiff ℝ 2 U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v y : F, ‖v‖ ≤ 1 → ‖y‖ ≤ 1 → ‖U (v + y) + U (v - y) - 2 * U v‖ ≤ M * ‖y‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ U) := hD.differentiable one_ne_zero
  have hd0 : Differentiable ℝ U := hU.differentiable two_ne_zero
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:F) 2).exists_bound_of_continuousOn
    (hD.continuous_fderiv one_ne_zero).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hL : ∀ a b : F, ‖a‖ ≤ 2 → ‖b‖ ≤ 2 → ‖fderiv ℝ U a - fderiv ℝ U b‖ ≤ B * ‖a - b‖ := by
    intro a b ha hb
    exact (convex_closedBall (0:F) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd1 x) hB (by simpa using hb) (by simpa using ha)
  refine ⟨2 * B, by positivity, fun v y hv hy => ?_⟩
  have key := (convex_closedBall (0:F) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => U (v + z) + U (v - z)) (f' := fun z => fderiv ℝ U (v + z) - fderiv ℝ U (v - z))
    (C := B * (2 * ‖y‖)) (x := 0) (y := y) ?_ ?_ (by simp) (by simp)
  · simp only [add_zero, sub_zero] at key
    calc _ = ‖U (v + y) + U (v - y) - (U v + U v)‖ := by congr 1; ring
      _ ≤ _ := key
      _ = _ := by ring
  · intro z _
    apply HasFDerivAt.hasFDerivWithinAt
    have h1 : HasFDerivAt (fun z => v + z) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).const_add v
    have h2 : HasFDerivAt (fun z => v - z) (-ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).const_sub v
    have h3 := (hd0 (v + z)).hasFDerivAt.comp z h1
    have h4 := (hd0 (v - z)).hasFDerivAt.comp z h2
    refine (h3.add h4).congr_fderiv ?_
    ext w; simp [sub_eq_add_neg]
  · intro z hz
    have hz : ‖z‖ ≤ ‖y‖ := by simpa using hz
    refine (hL _ _ ?_ ?_).trans ?_
    · exact (norm_add_le _ _).trans (by linarith)
    · exact (norm_sub_le _ _).trans (by linarith)
    · have : v + z - (v - z) = z + z := by abel
      rw [this]
      gcongr
      exact (norm_add_le _ _).trans (by linarith)

lemma diff_bound {u : UnitAddTorus (Fin d) → ℂ} (hu : IsTest u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖u (x + y) + u (x - y) - 2 * u x‖ ≤ M * torusDist 0 y ^ 2 := by
  have hu1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin d → ℝ => u (proj v)) := hu
  have hu2 : ContDiff ℝ 2 (fun v : Fin d → ℝ => u (proj v)) := by
    exact_mod_cast (contDiff_infty.mp hu1) 2
  obtain ⟨M, hM, h⟩ := calc_bound hu2
  refine ⟨M, hM, fun x y => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_rep x
  obtain ⟨w, hw, rfl⟩ := exists_rep y
  have hv1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs]; linarith [hv i]
  have hw1 : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs]; linarith [hw i]
  have h1 := h v w hv1 hw1
  have e1 : proj v + proj w = proj (v + w) := by ext i; simp [proj]
  have e2 : proj v - proj w = proj (v - w) := by ext i; simp [proj]
  rw [e1, e2]
  refine h1.trans ?_
  have h3 : ‖w‖ ≤ torusDist 0 (proj w) := by
    refine (pi_norm_le_iff_of_nonneg (td_nonneg _)).mpr fun i => ?_
    apply Real.le_sqrt_of_sq_le
    have := Finset.single_le_sum (f := fun i => dist ((0 : UnitAddTorus (Fin d)) i) (proj w i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) this
    simp only [Pi.zero_apply, dist_zero_left, proj, norm_coe (hw i), Real.norm_eq_abs]
  gcongr

lemma cont_test {u : UnitAddTorus (Fin d) → ℂ} (hu : IsTest u) : Continuous u :=
  quot_proj.continuous_iff.mpr hu.continuous

lemma integrand_eq (u : UnitAddTorus (Fin d) → ℂ) (x y : UnitAddTorus (Fin d)) :
    integrand α u x y = (u (x + y) + u (x - y) - 2 * u x) * ((wt α y : ℝ) : ℂ) := by
  rw [integrand, td_shift, wt, Real.rpow_neg (td_nonneg y), div_eq_mul_inv, Complex.ofReal_inv]

lemma norm_integrand {u : UnitAddTorus (Fin d) → ℂ} {M : ℝ}
    (h : ∀ x y, ‖u (x + y) + u (x - y) - 2 * u x‖ ≤ M * torusDist 0 y ^ 2)
    (x y : UnitAddTorus (Fin d)) :
    ‖integrand α u x y‖ ≤ M * (torusDist 0 y ^ 2 * wt α y) := by
  rw [integrand_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg y), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x y) (wt_nonneg y)

lemma meas_integrand {u : UnitAddTorus (Fin d) → ℂ} (hu : Continuous u) :
    Measurable (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => integrand α u q.1 q.2) := by
  simp_rw [integrand_eq]
  refine Measurable.mul ?_ (Complex.measurable_ofReal.comp (meas_wt.comp measurable_snd))
  exact Continuous.measurable (by fun_prop)

lemma integrable_integrand (hd : 1 ≤ d) (h2 : α < 2) {u : UnitAddTorus (Fin d) → ℂ}
    (hu : IsTest u) (x : UnitAddTorus (Fin d)) : Integrable (integrand α u x) := by
  obtain ⟨M, hM, h⟩ := diff_bound hu
  exact ((int_wt hd h2).const_mul M).mono'
    ((meas_integrand (cont_test hu)).comp measurable_prodMk_left).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_integrand h x y)

end torus
section fourier
variable {d : ℕ} {α : ℝ}
open OMA.S_mo_298082_c2 UnitAddTorus

lemma mF_add (k : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

lemma mF_neg (k : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    mFourier k (-y) = (starRingEnd ℂ) (mFourier k y) := by
  simp only [mFourier, ContinuousMap.coe_mk, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← fourier_neg, fourier_apply, fourier_apply, Pi.neg_apply, smul_neg, neg_smul]

lemma mF_zero (k : Fin d → ℤ) : mFourier k (0 : UnitAddTorus (Fin d)) = 1 := by
  simp [mFourier]

lemma mF_cancel (k : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    mFourier (-k) y * mFourier k y = 1 := by
  rw [← mFourier_add]; simp [mFourier_zero]

lemma mF_symm (k : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    mFourier k y + mFourier k (-y) = ((2 * (mFourier k y).re : ℝ) : ℂ) := by
  rw [mF_neg, Complex.add_conj]

lemma mF_proj (k : Fin d → ℤ) (v : Fin d → ℝ) :
    mFourier k (proj v) = Complex.exp (((2 * Real.pi * ∑ i, (k i : ℝ) * v i : ℝ) : ℂ) * Complex.I) := by
  have : ∀ i, fourier (k i) (proj v i) =
      Complex.exp (((2 * Real.pi * ((k i : ℝ) * v i) : ℝ) : ℂ) * Complex.I) := by
    intro i
    rw [proj, fourier_coe_apply]
    congr 1; push_cast; ring
  simp only [mFourier, ContinuousMap.coe_mk, this]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_mul, Finset.mul_sum]; push_cast; rfl

lemma test_mF (k : Fin d → ℤ) : IsTest (mFourier k : UnitAddTorus (Fin d) → ℂ) := by
  have : (fun v : Fin d → ℝ => mFourier k (fun i => (v i : UnitAddCircle))) =
      fun v => Complex.exp (((2 * Real.pi * ∑ i, (k i : ℝ) * v i : ℝ) : ℂ) * Complex.I) :=
    funext fun v => mF_proj k v
  unfold IsTest
  rw [this]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))

lemma test_const (c : ℂ) : IsTest (fun _ : UnitAddTorus (Fin d) => c) := contDiff_const

/-- the eigenvalue, written on the torus -/
noncomputable def lamT (α : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∫ y : UnitAddTorus (Fin d), (2 * (mFourier k y).re - 2) * wt α y

lemma lamT_eq (k : Fin d → ℤ) : lamT α k = lamE α k := by
  have hm : Measurable (fun y : UnitAddTorus (Fin d) => (2 * (mFourier k y).re - 2) * wt α y) :=
    (Continuous.measurable (by fun_prop)).mul meas_wt
  rw [lamT, ← mp_proj.map_eq, integral_map mp_proj.measurable.aemeasurable
    hm.aestronglyMeasurable, lamE]
  refine setIntegral_congr_fun meas_Cu fun y hy => ?_
  rw [wt, td_proj hy, mF_proj, Complex.exp_ofReal_mul_I_re]
  congr 4
  rw [inner_smul_left, PiLp.inner_apply]
  simp [fr, mul_comm]

lemma lap_mF (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    fracLap α (mFourier k) x = (lamT α k : ℂ) * mFourier k x := by
  have : ∀ y, integrand α (mFourier k) x y =
      mFourier k x * (((2 * (mFourier k y).re - 2) * wt α y : ℝ) : ℂ) := by
    intro y
    have h := mF_symm k y
    rw [integrand_eq, sub_eq_add_neg x y, mF_add, mF_add]
    push_cast at h ⊢
    rw [← h]; ring
  simp_rw [fracLap, this]
  rw [integral_const_mul, integral_complex_ofReal, lamT, mul_comm]

lemma coeff_def (u : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    mFourierCoeff u k = ∫ x, mFourier (-k) x * u x := by
  have h1 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have h2 : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi fun _ => AddCircle.haarAddCircle := by
    rw [volume_pi, h1]
  rw [h2]
  rfl

lemma coeff_lap (hd : 1 ≤ d) (h2 : α < 2) {u : UnitAddTorus (Fin d) → ℂ} (hu : IsTest u)
    (k : Fin d → ℤ) :
    mFourierCoeff (fracLap α u) k = (lamT α k : ℂ) * mFourierCoeff u k := by
  have hc := cont_test hu
  obtain ⟨M, hM, h⟩ := diff_bound hu
  have hb := (int_wt (d := d) (α := α) hd h2).const_mul M
  have e1 : mFourierCoeff (fracLap α u) k =
      ∫ x, ∫ y, mFourier (-k) x * integrand α u x y := by
    rw [coeff_def]
    congr 1; ext x
    rw [fracLap, integral_const_mul]
  have hprod : Integrable (Function.uncurry fun x y : UnitAddTorus (Fin d) =>
      mFourier (-k) x * integrand α u x y) (volume.prod volume) := by
    have hg : Integrable (fun q : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        M * (torusDist 0 q.2 ^ 2 * wt α q.2)) (volume.prod volume) := hb.comp_snd volume
    refine hg.mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (Continuous.measurable (by fun_prop)).mul (meas_integrand hc)
    · simp only [Function.uncurry]
      rw [norm_mul]
      have : ‖mFourier (-k) q.1‖ ≤ 1 := by
        have := (mFourier (-k)).norm_coe_le_norm q.1
        rwa [mFourier_norm] at this
      calc _ ≤ 1 * ‖integrand α u q.1 q.2‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact norm_integrand h _ _
  have e2 : ∀ y, ∫ x, mFourier (-k) x * integrand α u x y =
      (((2 * (mFourier k y).re - 2) * wt α y : ℝ) : ℂ) * mFourierCoeff u k := by
    intro y
    have icont : ∀ f : UnitAddTorus (Fin d) → ℂ, Continuous f → Integrable f := fun f hf =>
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have sh : ∀ z, ∫ x, mFourier (-k) x * u (x + z) = mFourier k z * mFourierCoeff u k := by
      intro z
      have : ∀ x, mFourier (-k) x * u (x + z) =
          mFourier k z * (mFourier (-k) (x + z) * u (x + z)) := by
        intro x
        have := mF_cancel k z
        rw [mF_add]
        linear_combination (- mFourier (-k) x * u (x + z)) * this
      simp_rw [this]
      rw [integral_const_mul, integral_add_right_eq_self
        (fun x => mFourier (-k) x * u x) z, coeff_def]
    have e3 : ∀ x, mFourier (-k) x * integrand α u x y = ((wt α y : ℝ) : ℂ) *
        (mFourier (-k) x * u (x + y) + mFourier (-k) x * u (x + -y) -
          2 * (mFourier (-k) x * u (x + 0))) := by
      intro x; rw [integrand_eq, add_zero, sub_eq_add_neg x y]; ring
    simp_rw [e3]
    rw [integral_const_mul, integral_sub, integral_add, integral_const_mul, sh, sh, sh, mF_zero]
    · have := mF_symm k y
      push_cast at this ⊢
      linear_combination ((wt α y : ℝ) : ℂ) * mFourierCoeff u k * this
    all_goals exact icont _ (by fun_prop)
  rw [e1, integral_integral_swap hprod]
  simp_rw [e2]
  rw [integral_mul_const, integral_complex_ofReal, lamT]

lemma lamT_ne (hd : 1 ≤ d) (h2 : α < 2) {k : Fin d → ℤ} (hk : k ≠ 0) : lamT α k ≠ 0 := by
  intro h0
  have hle : ∀ y, (mFourier k y).re ≤ 1 := by
    intro y
    have h1 := (mFourier k).norm_coe_le_norm y
    rw [mFourier_norm] at h1
    exact (Complex.re_le_norm _).trans h1
  have hint : Integrable (fun y : UnitAddTorus (Fin d) => (2 - 2 * (mFourier k y).re) * wt α y) := by
    have h := (integrable_integrand hd h2 (test_mF k) 0).re.neg
    refine h.congr (Eventually.of_forall fun y => ?_)
    have h3 := mF_symm k y
    simp only [Pi.neg_apply]
    rw [integrand_eq, zero_add, zero_sub, mF_zero, h3]
    rw [show (((2 * (mFourier k y).re : ℝ) : ℂ) - 2 * 1) * ((wt α y : ℝ) : ℂ) =
      (((2 * (mFourier k y).re - 2) * wt α y : ℝ) : ℂ) by push_cast; ring]
    rw [RCLike.re_eq_complex_re, Complex.ofReal_re]; ring
  have hz : ∫ y : UnitAddTorus (Fin d), (2 - 2 * (mFourier k y).re) * wt α y = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← h0, lamT]
    congr 1; ext y; ring
  rw [integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (by linarith [hle y]) (wt_nonneg y)) hint] at hz
  have hae : (fun y : UnitAddTorus (Fin d) => (mFourier k y).re) =ᵐ[volume] fun _ => 1 := by
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply, mul_eq_zero] at hy
    rcases hy with hy | hy
    · linarith
    · have htd : torusDist 0 y = 0 := by
        by_contra hne
        have : 0 < torusDist 0 y := lt_of_le_of_ne (td_nonneg y) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos this _).ne' hy
      have hy0 : y = 0 := by
        rw [torusDist, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _),
          Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at htd
        ext i
        have := htd i (Finset.mem_univ i)
        rw [sq_eq_zero_iff, dist_eq_zero] at this
        exact this.symm
      rw [hy0, mF_zero]; simp
  have hall := (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).mp hae
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  have h5 := congrFun hall (proj (Pi.single i (1 / (2 * (k i : ℝ)))))
  rw [mF_proj, Complex.exp_ofReal_mul_I_re] at h5
  have : 2 * Real.pi * ∑ j, (k j : ℝ) * (Pi.single i (1 / (2 * (k i : ℝ))) : Fin d → ℝ) j =
      Real.pi := by
    rw [Finset.sum_eq_single i]
    · simp; field_simp
    · intro j _ hj; simp [hj]
    · simp
  rw [this, Real.cos_pi] at h5
  norm_num at h5

lemma eq_of_coeff {u : UnitAddTorus (Fin d) → ℂ} (hu : Continuous u)
    (h : ∀ k, k ≠ 0 → mFourierCoeff u k = 0) (x : UnitAddTorus (Fin d)) :
    u x = mFourierCoeff u 0 := by
  have hs : Summable (mFourierCoeff (⟨u, hu⟩ : C(UnitAddTorus (Fin d), ℂ))) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => h k (by simpa using hk)
  have h1 := hasSum_mFourier_series_apply_of_summable hs x
  have h2 := hasSum_single (f := fun i => mFourierCoeff
    (⟨u, hu⟩ : C(UnitAddTorus (Fin d), ℂ)) i • mFourier i x) 0 (fun k hk => by
      have : mFourierCoeff (⟨u, hu⟩ : C(UnitAddTorus (Fin d), ℂ)) k = 0 := h k hk
      simp only [this, zero_smul])
  have h3 := h1.unique h2
  simpa [mFourier_zero] using h3

lemma coeff_eig (hd : 1 ≤ d) (h2 : α < 2) {u : UnitAddTorus (Fin d) → ℂ} (hu : IsTest u) {μ : ℂ}
    (h : ∀ x, fracLap α u x = μ * u x) (k : Fin d → ℤ) :
    (lamT α k : ℂ) * mFourierCoeff u k = μ * mFourierCoeff u k := by
  rw [← coeff_lap hd h2 hu, funext h]
  rw [coeff_def, coeff_def, ← integral_const_mul]
  congr 1; ext x; ring

end fourier
end OMA.P_mo_298082_c2

open OMA.P_mo_298082_c2 OMA.S_mo_298082_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_298082_c2.main := by
  intro d α hd h0 h2
  have hG1 := Real.Gamma_pos_of_pos (show 0 < ((d:ℝ) + α) / 2 by positivity)
  have hG2 := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  refine ⟨fun u hu x => integrable_integrand hd h2 hu x, fun u hu => ⟨fun h => ?_, ?_⟩, ?_, ?_,
    lamT α, lap_mF, fun μ => ⟨?_, ?_⟩, ?_⟩
  · refine ⟨UnitAddTorus.mFourierCoeff u 0, eq_of_coeff (cont_test hu) fun k hk => ?_⟩
    have h1 := coeff_eig hd h2 hu (μ := 0) (fun x => by rw [h x, zero_mul]) k
    rw [zero_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd (by exact_mod_cast h1) (lamT_ne hd h2 hk)
    · exact h1
  · rintro ⟨c, hc⟩ x
    have : ∀ y, integrand α u x y = 0 := fun y => by
      rw [integrand_eq, hc, hc, hc]; ring
    simp [fracLap, this]
  · unfold growthConst; positivity
  · exact mul_pos two_pos (shift_pos hd h0)
  · rintro ⟨u, hu, ⟨x, hx⟩, h⟩
    by_contra hne
    push Not at hne
    have hz : ∀ k, UnitAddTorus.mFourierCoeff u k = 0 := fun k => by
      have h1 := coeff_eig hd h2 hu h k
      have h3 : ((lamT α k : ℂ) - μ) * UnitAddTorus.mFourierCoeff u k = 0 := by
        rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (hne k).symm)
    exact hx (by rw [eq_of_coeff (cont_test hu) (fun k _ => hz k) x, hz 0])
  · rintro ⟨k, rfl⟩
    refine ⟨UnitAddTorus.mFourier k, test_mF k, ⟨0, ?_⟩, lap_mF k⟩
    rw [mF_zero]; exact one_ne_zero
  · refine (asym hd h0 h2).congr fun k => ?_
    rw [lamT_eq]
