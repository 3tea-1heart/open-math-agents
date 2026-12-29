import OMAStatements.S_mo_475124_c2

namespace OMA.P_mo_475124_c2
open MeasureTheory ProbabilityTheory ComplexConjugate

noncomputable def V (v : ℂ) : ℂ := v / conj v

lemma V_meas : Measurable V := by
  unfold V; exact measurable_id.div (Complex.continuous_conj.measurable)

lemma V_norm (v : ℂ) : ‖V v‖ ≤ 1 := by
  unfold V
  rw [norm_div, Complex.norm_conj]
  exact div_self_le_one _

lemma V_rot (α : ℝ) (β z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    V (α * (Complex.exp (θ / 2 * Complex.I) * z) + β * conj (Complex.exp (θ / 2 * Complex.I) * z))
      = (α * (z / conj z) * circleMap 0 1 θ + β) / (α + conj β * (z / conj z) * circleMap 0 1 θ) := by
  have hz' : conj z ≠ 0 := by simpa using hz
  have hs : Complex.exp (θ / 2 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hc : conj (Complex.exp (θ / 2 * Complex.I)) = (Complex.exp (θ / 2 * Complex.I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    have h2 : conj (2:ℂ) = 2 := Complex.conj_ofNat 2
    simp [h2]
  have he : circleMap 0 1 θ = Complex.exp (θ / 2 * Complex.I) * Complex.exp (θ / 2 * Complex.I) := by
    rw [circleMap_zero, ← Complex.exp_add]; simp only [Complex.ofReal_one, one_mul]
    congr 1; ring
  rw [he]
  unfold V
  simp only [map_add, map_mul, hc, Complex.conj_ofReal, map_inv₀, Complex.conj_conj, inv_inv]
  generalize Complex.exp (θ / 2 * Complex.I) = s at *
  generalize conj z = w at *
  have hk : s⁻¹ * w ≠ 0 := mul_ne_zero (inv_ne_zero hs) hz'
  rw [← mul_div_mul_right (α * (z / w) * (s * s) + β) _ hk]
  congr 1 <;> field_simp

lemma avg (α : ℝ) (β ζ : ℂ) (hζ : ‖ζ‖ = 1) (h : ‖β‖ < α) (k : ℕ) :
    Real.circleAverage (fun w => ((α * ζ * w + β) / (α + conj β * ζ * w)) ^ k) 0 1 = (β / α) ^ k := by
  have hd : DiffContOnCl ℂ (fun w => ((α * ζ * w + β) / (α + conj β * ζ * w)) ^ k)
      (Metric.ball 0 |1|) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by
      have := Metric.closure_ball_subset_closedBall hw
      simpa using this
    have hne : (α + conj β * ζ * w : ℂ) ≠ 0 := by
      intro h0
      have h1 : (α : ℂ) = - (conj β * ζ * w) := by linear_combination h0
      have h2 := congrArg norm h1
      rw [norm_neg, norm_mul, norm_mul, hζ, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs] at h2
      have := le_abs_self α
      nlinarith [norm_nonneg β, norm_nonneg w]
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  rw [hd.circleAverage]
  simp

lemma ae_ne (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 S), x ≠ 0 := by
  have : ∃ i, S i i ≠ 0 := by
    by_contra! h
    exact h0 (hS.trace_eq_zero_iff.1 (by simp [Matrix.trace, h]))
  obtain ⟨i, hi⟩ := this
  have hm := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hn : (S i i).toNNReal ≠ 0 := by
    have := hS.diag_nonneg (i := i)
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact lt_of_le_of_ne this (Ne.symm hi)
  have := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ (Fin 2)) i) hn
  have h1 : ∀ᵐ t ∂(gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) (S i i).toNNReal), t ≠ 0 :=
    Measure.ae_ne _ _
  filter_upwards [hm.quasiMeasurePreserving.ae h1] with x hx hx0
  exact hx (by simp [hx0])

noncomputable def J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

lemma J_apply (x : EuclideanSpace ℝ (Fin 2)) : J x = x 0 + x 1 * Complex.I := by
  unfold J
  rw [← Complex.orthonormalBasisOneI.sum_repr_symm]
  simp [Fin.sum_univ_two]

lemma ae_ne' : ∀ᵐ z ∂(stdGaussian ℂ), z ≠ 0 := by
  rw [← stdGaussian_map J]
  refine (ae_map_iff (p := fun z : ℂ => z ≠ 0) (by fun_prop) (measurableSet_singleton (0:ℂ)).compl).2 ?_
  rw [← multivariateGaussian_zero_one]
  filter_upwards [ae_ne 1 Matrix.PosSemidef.one one_ne_zero] with x hx
  simpa using hx

lemma key (α : ℝ) (β : ℂ) (h : ‖β‖ < α) (k : ℕ) :
    ∫ z, V (α * z + β * conj z) ^ k ∂(stdGaussian ℂ) = (β / α) ^ k := by
  set g : ℂ → ℂ := fun z => V (α * z + β * conj z) ^ k with hg
  have hgm : Measurable g := by
    have : Measurable (fun z : ℂ => α * z + β * conj z) := by
      have := Complex.continuous_conj
      exact Continuous.measurable (by fun_prop)
    exact (V_meas.comp this).pow_const k
  have hgn : ∀ z, ‖g z‖ ≤ 1 := fun z => by
    simp only [hg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (V_norm _)
  have hrot : ∀ θ : ℝ, ∫ z, g (Complex.exp (θ / 2 * Complex.I) * z) ∂(stdGaussian ℂ)
      = ∫ z, g z ∂(stdGaussian ℂ) := by
    intro θ
    conv_rhs => rw [← stdGaussian_map (rotation (Circle.exp (θ / 2)))]
    rw [integral_map (by fun_prop) hgm.aestronglyMeasurable]
    simp [rotation_apply, Circle.coe_exp]
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (z : ℂ) => g (Complex.exp (θ / 2 * Complex.I) * z))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (stdGaussian ℂ)) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      ⟨by simp [Set.uIoc]⟩
    refine Integrable.of_bound (C := 1) ?_ (.of_forall fun p => hgn _)
    apply Measurable.aestronglyMeasurable
    exact hgm.comp (Continuous.measurable (by fun_prop))
  have h1 : ∫ z, g z ∂(stdGaussian ℂ) = (2 * Real.pi)⁻¹ • ∫ θ in (0:ℝ)..(2 * Real.pi),
      ∫ z, g (Complex.exp (θ / 2 * Complex.I) * z) ∂(stdGaussian ℂ) := by
    simp_rw [hrot]
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [h1, intervalIntegral_integral_swap hint, ← integral_smul]
  have h2 : ∀ᵐ z ∂(stdGaussian ℂ), (2 * Real.pi)⁻¹ • ∫ θ in (0:ℝ)..(2 * Real.pi),
      g (Complex.exp (θ / 2 * Complex.I) * z) = (β / α) ^ k := by
    filter_upwards [ae_ne'] with z hz
    rw [← avg α β (z / conj z) (by simp [hz]) h k]
    unfold Real.circleAverage
    simp only [hg, V_rot α β z hz]
  rw [integral_congr_ae h2]
  simp

lemma V_meas' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => V (x 0 + x 1 * Complex.I)) :=
  V_meas.comp (Continuous.measurable (by fun_prop))

open scoped MatrixOrder in
lemma moment (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) :
    ∃ p q r : ℝ, 0 < p + r ∧ 0 ≤ p * r - q ^ 2 ∧ S 0 0 = p ^ 2 + q ^ 2 ∧ S 0 1 = q * (p + r) ∧
      S 1 1 = q ^ 2 + r ^ 2 ∧ S 1 0 = q * (p + r) ∧
      ∀ k : ℕ, ∫ x, V (x 0 + x 1 * Complex.I) ^ k ∂(multivariateGaussian 0 S) =
        (((p - r) / (p + r) : ℝ) + ((2 * q / (p + r) : ℝ) : ℂ) * Complex.I) ^ k := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
  have hRS : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hmap : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) := rfl
  have hae := ae_ne S hS h0
  generalize CFC.sqrt S = R at hR hRS hmap
  have hsym : R 1 0 = R 0 1 := by simpa using hR.isHermitian.apply 0 1
  have hp : 0 ≤ R 0 0 := hR.diag_nonneg
  have hr : 0 ≤ R 1 1 := hR.diag_nonneg
  have hdet : 0 ≤ R 0 0 * R 1 1 - R 0 1 ^ 2 := by
    have := hR.det_nonneg
    rw [Matrix.det_fin_two, hsym] at this
    linarith
  have h00 : S 0 0 = R 0 0 ^ 2 + R 0 1 ^ 2 := by
    rw [← hRS]; simp [Matrix.mul_apply, Fin.sum_univ_two, hsym]; ring
  have h01 : S 0 1 = R 0 1 * (R 0 0 + R 1 1) := by
    rw [← hRS]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h10 : S 1 0 = R 0 1 * (R 0 0 + R 1 1) := by
    rw [← hRS]; simp [Matrix.mul_apply, Fin.sum_univ_two, hsym]; ring
  have h11 : S 1 1 = R 0 1 ^ 2 + R 1 1 ^ 2 := by
    rw [← hRS]; simp [Matrix.mul_apply, Fin.sum_univ_two, hsym]; ring
  have hpos : 0 < R 0 0 + R 1 1 := by
    rcases (add_nonneg hp hr).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : R 0 0 = 0 := by linarith
      have e2 : R 1 1 = 0 := by linarith
      have e3 : R 0 1 = 0 := by
        rw [e1] at hdet
        have : R 0 1 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      apply h0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, e1, e2, e3]
  refine ⟨R 0 0, R 0 1, R 1 1, hpos, hdet, h00, h01, h11, h10, fun k => ?_⟩
  set p := R 0 0
  set q := R 0 1
  set r := R 1 1
  set α : ℝ := (p + r) / 2 with hα
  set β : ℂ := ((p - r) / 2 : ℝ) + (q : ℂ) * Complex.I with hβ
  have hαp : 0 < α := by positivity
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hαp.ne'
  have hba : (((p - r) / (p + r) : ℝ) + ((2 * q / (p + r) : ℝ) : ℂ) * Complex.I) = β / α := by
    have : (p + r : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hα, hβ]; push_cast; field_simp
  have hnb : ‖β‖ ^ 2 = α ^ 2 - (p * r - q ^ 2) := by
    rw [hβ, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, hα]; ring
  have hlin : ∀ z : EuclideanSpace ℝ (Fin 2),
      (((0 + Matrix.toEuclideanCLM (𝕜 := ℝ) R z : EuclideanSpace ℝ (Fin 2)) 0 : ℝ) : ℂ) +
        (((0 + Matrix.toEuclideanCLM (𝕜 := ℝ) R z : EuclideanSpace ℝ (Fin 2)) 1 : ℝ) : ℂ) * Complex.I
        = α * J z + β * conj (J z) := by
    intro z
    have hI := Complex.I_sq
    rw [J_apply]
    simp only [zero_add, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, hsym, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hα, hβ]; push_cast
    linear_combination (q * z 1 : ℂ) * hI
  have hTm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      0 + Matrix.toEuclideanCLM (𝕜 := ℝ) R x) := Continuous.measurable (by fun_prop)
  rw [hba]
  rcases hdet.lt_or_eq with hlt | heq
  · have hbl : ‖β‖ < α := by
      apply lt_of_pow_lt_pow_left₀ 2 hαp.le; rw [hnb]; linarith
    rw [← key α β hbl k, hmap, integral_map hTm.aemeasurable
      (V_meas'.pow_const k).aestronglyMeasurable, ← stdGaussian_map J, integral_map (by fun_prop)]
    · simp_rw [hlin]
    · apply Measurable.aestronglyMeasurable
      refine Measurable.pow_const (V_meas.comp ?_) k
      have := Complex.continuous_conj
      exact Continuous.measurable (by fun_prop)
  · have hbb : β * conj β = α * α := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnb, ← heq]; push_cast; ring
    have hcon : ∀ᵐ x ∂(multivariateGaussian 0 S), V (x 0 + x 1 * Complex.I) ^ k = (β / α) ^ k := by
      rw [hmap] at hae ⊢
      have hae' := ae_of_ae_map hTm.aemeasurable hae
      rw [ae_map_iff hTm.aemeasurable (measurableSet_eq_fun (V_meas'.pow_const k) measurable_const)]
      filter_upwards [hae'] with z hz
      have hne : J (0 + Matrix.toEuclideanCLM (𝕜 := ℝ) R z) ≠ 0 := by simpa using hz
      rw [J_apply, hlin] at hne
      rw [hlin]
      congr 1
      unfold V
      rw [div_eq_div_iff ((map_ne_zero _).2 hne) hαc]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      linear_combination (-(J z)) * hbb
    rw [integral_congr_ae hcon]
    simp

open OMA.S_mo_475124_c2

lemma lin (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) (a b : ℝ)
    (h : ∀ k : ℕ, ∫ x, V (x 0 + x 1 * Complex.I) ^ k ∂(multivariateGaussian 0 S) =
        ((a : ℂ) + (b : ℂ) * Complex.I) ^ k)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c0 c1 d1 c2 d2 : ℝ)
    (hf : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 0 ^ 2 + x 1 ^ 2 → f x = c0 +
      c1 * ((x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)) + d1 * (2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) +
      c2 * (((x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)) ^ 2 -
        (2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) ^ 2) +
      d2 * (2 * ((x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2)) *
        (2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)))) :
    E S f = c0 + c1 * a + d1 * b + c2 * (a ^ 2 - b ^ 2) + d2 * (2 * a * b) := by
  have hi : ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 2) => V (x 0 + x 1 * Complex.I) ^ k)
      (multivariateGaussian 0 S) := fun k =>
    Integrable.of_bound (C := 1) (V_meas'.pow_const k).aestronglyMeasurable
      (.of_forall fun x => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (V_norm _))
  have hre : ∀ k : ℕ, ∫ x, (V (x 0 + x 1 * Complex.I) ^ k).re ∂(multivariateGaussian 0 S) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ k).re := fun k => by
    rw [← h k]; exact Complex.reCLM.integral_comp_comm (hi k)
  have him : ∀ k : ℕ, ∫ x, (V (x 0 + x 1 * Complex.I) ^ k).im ∂(multivariateGaussian 0 S) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ k).im := fun k => by
    rw [← h k]; exact Complex.imCLM.integral_comp_comm (hi k)
  have ire : ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 2) =>
      (V (x 0 + x 1 * Complex.I) ^ k).re) (multivariateGaussian 0 S) := fun k => (hi k).re
  have iim : ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 2) =>
      (V (x 0 + x 1 * Complex.I) ^ k).im) (multivariateGaussian 0 S) := fun k => (hi k).im
  have hfa : f =ᵐ[multivariateGaussian 0 S] fun x => c0 + c1 * (V (x 0 + x 1 * Complex.I) ^ 1).re +
      d1 * (V (x 0 + x 1 * Complex.I) ^ 1).im + c2 * (V (x 0 + x 1 * Complex.I) ^ 2).re +
      d2 * (V (x 0 + x 1 * Complex.I) ^ 2).im := by
    filter_upwards [ae_ne S hS h0] with x hx
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hn
      have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      ext i
      fin_cases i <;> simp [e0, e1]
    have hV : V (x 0 + x 1 * Complex.I) = (((x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) +
        ((2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hne : (x 0 + x 1 * Complex.I : ℂ) ≠ 0 := by
        rw [← J_apply]; simpa using hx
      have hc : ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2) ≠ 0 := by
        have h3 := Complex.ofReal_ne_zero.2 hpos.ne'
        push_cast at h3
        exact h3
      have hI := Complex.I_sq
      unfold V
      rw [div_eq_iff ((map_ne_zero _).2 hne)]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      field_simp
      linear_combination (2 * (x 0 : ℂ) * (x 1 : ℂ) ^ 2) * hI
    rw [hf x hpos, hV]
    generalize (x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) = A
    generalize 2 * x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) = B
    simp [pow_two]
    left
    ring
  unfold E
  rw [integral_congr_ae hfa, integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, hre, him, integral_const, probReal_univ, one_smul]
  simp [pow_two]
  left
  ring

end OMA.P_mo_475124_c2

open OMA.S_mo_475124_c2 OMA.P_mo_475124_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_475124_c2.main := by
  intro S hS h0
  obtain ⟨p, q, r, hpos, hdet, h00, h01, h11, h10, hm⟩ := moment S hS h0
  have L := lin S hS h0 _ _ hm
  have hl0 : 0 ≤ hS.isHermitian.eigenvalues 0 := hS.eigenvalues_nonneg 0
  have hl1 : 0 ≤ hS.isHermitian.eigenvalues 1 := hS.eigenvalues_nonneg 1
  have hd : hS.isHermitian.eigenvalues 0 * hS.isHermitian.eigenvalues 1 = (p * r - q ^ 2) ^ 2 := by
    have := hS.isHermitian.det_eq_prod_eigenvalues
    rw [Matrix.det_fin_two, Fin.prod_univ_two, h00, h01, h10, h11] at this
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]; ring
  have ht : hS.isHermitian.eigenvalues 0 + hS.isHermitian.eigenvalues 1 =
      p ^ 2 + q ^ 2 + (q ^ 2 + r ^ 2) := by
    have := hS.isHermitian.trace_eq_sum_eigenvalues
    rw [Matrix.trace_fin_two, Fin.sum_univ_two, h00, h11] at this
    simp only [RCLike.ofReal_real_eq_id, id] at this
    exact this.symm
  have hsd : √(hS.isHermitian.eigenvalues 0 * hS.isHermitian.eigenvalues 1) = p * r - q ^ 2 := by
    rw [hd, Real.sqrt_sq hdet]
  have hsq : (√(hS.isHermitian.eigenvalues 0) + √(hS.isHermitian.eigenvalues 1)) ^ 2 =
      (p + r) ^ 2 := by
    rw [Real.sqrt_mul hl0] at hsd
    rw [add_sq, Real.sq_sqrt hl0, Real.sq_sqrt hl1]
    linarith
  have hy2 : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 < x 0 ^ 2 + x 1 ^ 2 →
      y i x ^ 2 = x i ^ 2 / (x 0 ^ 2 + x 1 ^ 2) := fun i x hx => by
    unfold y; rw [div_pow, Real.sq_sqrt hx.le]
  have hy11 : ∀ (x : EuclideanSpace ℝ (Fin 2)), 0 < x 0 ^ 2 + x 1 ^ 2 →
      y 0 x * y 1 x = x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) := fun x hx => by
    unfold y; rw [div_mul_div_comm, Real.mul_self_sqrt hx.le]
  rw [hsq, hsd, h00, h01, h11]
  rw [L (fun x => x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2)) 0 0 (1/2) 0 0
      (fun x hx => by field_simp; ring),
    L (fun x => x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) (1/2) (1/2) 0 0 0
      (fun x hx => by field_simp; ring),
    L (fun x => x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) (1/2) (-1/2) 0 0 0
      (fun x hx => by field_simp; ring),
    L (fun x => y 0 x * y 1 x) 0 0 (1/2) 0 0
      (fun x hx => by simp only [hy11 x hx]; field_simp; ring),
    L (fun x => y 0 x ^ 2) (1/2) (1/2) 0 0 0
      (fun x hx => by simp only [hy2 0 x hx]; field_simp; ring),
    L (fun x => y 1 x ^ 2) (1/2) (-1/2) 0 0 0
      (fun x hx => by simp only [hy2 1 x hx]; field_simp; ring),
    L (fun x => y 0 x ^ 2 * y 1 x ^ 2) (1/8) 0 0 (-1/8) 0
      (fun x hx => by simp only [hy2 0 x hx, hy2 1 x hx]; field_simp; ring),
    L (fun x => y 0 x ^ 3 * y 1 x) 0 0 (1/4) 0 (1/8)
      (fun x hx => by
        have : y 0 x ^ 3 * y 1 x = y 0 x ^ 2 * (y 0 x * y 1 x) := by ring
        simp only [this, hy2 0 x hx, hy11 x hx]; field_simp; ring),
    L (fun x => y 0 x * y 1 x ^ 3) 0 0 (1/4) 0 (-1/8)
      (fun x hx => by
        have : y 0 x * y 1 x ^ 3 = y 1 x ^ 2 * (y 0 x * y 1 x) := by ring
        simp only [this, hy2 1 x hx, hy11 x hx]; field_simp; ring),
    L (fun x => y 0 x ^ 4) (3/8) (1/2) 0 (1/8) 0
      (fun x hx => by
        have : y 0 x ^ 4 = (y 0 x ^ 2) ^ 2 := by ring
        simp only [this, hy2 0 x hx]; field_simp; ring),
    L (fun x => y 1 x ^ 4) (3/8) (-1/2) 0 (1/8) 0
      (fun x hx => by
        have : y 1 x ^ 4 = (y 1 x ^ 2) ^ 2 := by ring
        simp only [this, hy2 1 x hx]; field_simp; ring)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
