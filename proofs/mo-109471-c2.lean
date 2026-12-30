import OMAStatements.S_mo_109471_c2

namespace OMA.P_mo_109471_c2

open MeasureTheory ProbabilityTheory Matrix Filter Topology OMA.S_mo_109471_c2
open scoped RealInnerProductSpace

variable {n : ℕ}

lemma dot_eq (x y : EuclideanSpace ℝ (Fin n)) : x ⬝ᵥ y = ⟪y, x⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct]

lemma dot_mul_eq (S : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    x ⬝ᵥ S *ᵥ y = ⟪x, WithLp.toLp 2 (S *ᵥ y)⟫ := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct]

open scoped MatrixOrder in
lemma exists_root {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) : ∃ B, T = star B * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg

lemma cov_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 S) P)
    (u w : EuclideanSpace ℝ (Fin n)) :
    cov[fun ω ↦ ⟪u, X ω⟫, fun ω ↦ ⟪w, X ω⟫; P] = u ⬝ᵥ S *ᵥ w := by
  rw [← covarianceBilin_multivariateGaussian (μ := 0) hS,
    covarianceBilin_apply_eq_cov (IsGaussian.memLp_id _ 2 (by simp))]
  exact hX.covariance_fun_comp (f := fun x ↦ ⟪u, x⟫) (g := fun x ↦ ⟪w, x⟫) (by fun_prop) (by fun_prop)

lemma prob_part {S : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} (hS : S.PosSemidef)
    (hb : 0 < b ⬝ᵥ S *ᵥ b)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hm : Measurable X) (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P[X | MeasurableSpace.comap (fun ω ↦ X ω ⬝ᵥ b) inferInstance]
          =ᵐ[P] (fun ω ↦ closedForm S b (X ω ⬝ᵥ b)) := by
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S *ᵥ b) with hv
  set σ2 : ℝ := b ⬝ᵥ S *ᵥ b with hσ
  have hG : HasGaussianLaw X P := hX.hasGaussianLaw
  simp only [dot_eq]
  set Y : Ω → ℝ := fun ω ↦ ⟪b, X ω⟫ with hY
  have hYm : Measurable Y := by fun_prop
  have hle : MeasurableSpace.comap Y inferInstance ≤ mΩ := hYm.comap_le
  set R : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X ω - (Y ω / σ2) • v with hR
  have hRm : Measurable R := by fun_prop
  have hind : IndepFun R Y P := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      ((ContinuousLinearMap.id ℝ _) - (σ2⁻¹ • (innerSL ℝ b)).smulRight v).prod (innerSL ℝ b)
    have h1 : HasGaussianLaw (fun ω ↦ (R ω, Y ω)) P := by
      convert hG.map_of_measurable L L.continuous.measurable using 1
      ext1 ω
      simp [L, hR, hY, div_eq_inv_mul]
    refine h1.indepFun_of_covariance_inner fun u y ↦ ?_
    have e1 : (fun ω ↦ ⟪u, R ω⟫) = fun ω ↦ ⟪u - (⟪u, v⟫ / σ2) • b, X ω⟫ := by
      ext ω
      simp only [hR, hY, inner_sub_right, inner_sub_left, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have e2 : (fun ω ↦ ⟪y, Y ω⟫) = fun ω ↦ ⟪y • b, X ω⟫ := by
      ext ω
      simp [hY, inner_smul_left, mul_comm]
    rw [e1, e2, cov_eq hS hX, dot_mul_eq]
    have e3 : (WithLp.toLp 2 (S *ᵥ (y • b : EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n)) = y • v := by
      simp [hv, mulVec_smul]
    have e4 : ⟪b, v⟫ = σ2 := by rw [hσ, dot_mul_eq]
    rw [e3, inner_smul_right, inner_sub_left, inner_smul_left, e4]
    simp only [conj_trivial]
    field_simp
    ring
  have hXi : Integrable X P := hG.integrable
  have hYi : Integrable Y P := hXi.const_inner b
  have hgi : Integrable (fun ω ↦ (Y ω / σ2) • v) P := (hYi.div_const _).smul_const _
  have hRi : Integrable R P := hXi.sub hgi
  have hX0 : ∫ ω, X ω ∂P = 0 := by rw [hX.integral_eq]; simp
  have hY0 : ∫ ω, Y ω ∂P = 0 := by
    rw [hY, integral_inner hXi, hX0, inner_zero_right]
  have hR0 : ∫ ω, R ω ∂P = 0 := by
    rw [hR, integral_sub hXi hgi, hX0, integral_smul_const, integral_div, hY0]
    simp
  have hsum : X = R + fun ω ↦ (Y ω / σ2) • v := by ext1 ω; simp [hR]
  have hc1 := condExp_indep_eq (μ := P) hRm.comap_le hle
    (f := R) (Measurable.stronglyMeasurable (comap_measurable R)) hind
  have hc2 : P[(fun ω ↦ (Y ω / σ2) • v) | MeasurableSpace.comap Y inferInstance] = fun ω ↦ (Y ω / σ2) • v := by
    refine condExp_of_stronglyMeasurable hle ?_ hgi
    refine Measurable.stronglyMeasurable ?_
    have : Measurable[MeasurableSpace.comap Y inferInstance] Y := comap_measurable Y
    fun_prop
  have hc3 := condExp_add hRi hgi (MeasurableSpace.comap Y inferInstance)
  rw [← hsum] at hc3
  filter_upwards [hc1, hc3] with ω h1 h3
  rw [h3, Pi.add_apply, h1, hc2, hR0, zero_add]
  rfl

lemma pos_part {S : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} (hS : S.PosSemidef)
    (hb : 0 < b ⬝ᵥ S *ᵥ b)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hm : Measurable X) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (c ε : ℝ) (hε : 0 < ε) : 0 < P {ω | |X ω ⬝ᵥ b - c| < ε} := by
  have hG : HasGaussianLaw X P := hX.hasGaussianLaw
  simp only [dot_eq]
  have hYm : Measurable (fun ω ↦ ⟪b, X ω⟫) := by fun_prop
  have hYG : HasGaussianLaw (fun ω ↦ ⟪b, X ω⟫) P :=
    hG.map_of_measurable (innerSL ℝ b) (innerSL ℝ b).continuous.measurable
  have hvar : Var[fun ω ↦ ⟪b, X ω⟫; P] = b ⬝ᵥ S *ᵥ b := by
    rw [← covariance_self hYm.aemeasurable, cov_eq hS hX]
  have hmap := hYG.map_eq_gaussianReal
  rw [hvar] at hmap
  have h1 : P {ω | |⟪b, X ω⟫ - c| < ε} = P.map (fun ω ↦ ⟪b, X ω⟫) (Metric.ball c ε) := by
    rw [Measure.map_apply hYm measurableSet_ball]
    rfl
  rw [h1, hmap, pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' (∫ ω, ⟪b, X ω⟫ ∂P)
    (v := (b ⬝ᵥ S *ᵥ b).toNNReal) (by simpa using hb) h0
  exact (Metric.measure_ball_pos volume c hε).ne' this

lemma lim_part {S : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} (hS : S.PosSemidef)
    (hb : 0 < b ⬝ᵥ S *ᵥ b)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hm : Measurable X) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (c : ℝ) : Tendsto (fun ε : ℝ ↦ ∫ ω, X ω ∂(cond P {ω | |X ω ⬝ᵥ b - c| < ε})) (𝓝[>] 0)
          (𝓝 (closedForm S b c)) := by
  have hG : HasGaussianLaw X P := hX.hasGaussianLaw
  have hXi : Integrable X P := hG.integrable
  have hYm : Measurable (fun ω ↦ X ω ⬝ᵥ b) := by simp only [dot_eq]; fun_prop
  have hce := prob_part hS hb hm hX
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (S *ᵥ b) with hv
  set σ2 : ℝ := b ⬝ᵥ S *ᵥ b with hσ
  have key : ∀ ε : ℝ, 0 < ε →
      ‖∫ ω, X ω ∂(cond P {ω | |X ω ⬝ᵥ b - c| < ε}) - closedForm S b c‖ ≤ ε / σ2 * ‖v‖ := by
    intro ε hε
    set A : Set Ω := {ω | |X ω ⬝ᵥ b - c| < ε} with hA
    have hApos := pos_part hS hb hm hX c ε hε
    have hAm : MeasurableSet[MeasurableSpace.comap (fun ω ↦ X ω ⬝ᵥ b) inferInstance] A :=
      ⟨Metric.ball c ε, measurableSet_ball, rfl⟩
    have hAm' : MeasurableSet A := hYm.comap_le _ hAm
    have : IsProbabilityMeasure (cond P A) := cond_isProbabilityMeasure hApos.ne'
    have h1 : ∫ ω, X ω ∂(cond P A) = ∫ ω, closedForm S b (X ω ⬝ᵥ b) ∂(cond P A) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
        ← setIntegral_condExp hYm.comap_le hXi hAm]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae hce)
    have hi : Integrable (fun ω ↦ closedForm S b (X ω ⬝ᵥ b)) (cond P A) := by
      have : Integrable (fun ω ↦ closedForm S b (X ω ⬝ᵥ b)) P := integrable_condExp.congr hce
      exact (this.restrict (s := A)).smul_measure (by simpa using hApos.ne')
    have h2 : ∫ ω, X ω ∂(cond P A) - closedForm S b c
        = ∫ ω, (closedForm S b (X ω ⬝ᵥ b) - closedForm S b c) ∂(cond P A) := by
      rw [integral_sub hi (integrable_const _), h1]
      simp
    rw [h2]
    have h3 := norm_integral_le_of_norm_le_const (μ := cond P A)
      (f := fun ω ↦ closedForm S b (X ω ⬝ᵥ b) - closedForm S b c) (C := ε / σ2 * ‖v‖) ?_
    · simpa using h3
    · filter_upwards [ae_cond_mem hAm'] with ω hω
      have : closedForm S b (X ω ⬝ᵥ b) - closedForm S b c = ((X ω ⬝ᵥ b - c) / σ2) • v := by
        simp only [closedForm, ← hv, ← hσ]
        rw [← sub_smul, sub_div]
      rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hb]
      have : |X ω ⬝ᵥ b - c| < ε := hω
      gcongr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ key ε hε) ?_
  have : Tendsto (fun ε : ℝ ↦ ε / σ2 * ‖v‖) (𝓝 0) (𝓝 (0 / σ2 * ‖v‖)) :=
    (tendsto_id.div_const _).mul_const _
  simp only [zero_div, zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

/-! ### The plane integral -/

lemma gauss_int {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : (Fin k → ℝ) →ₗ[ℝ] F) (hL : Function.Injective L) :
    Integrable (fun s ↦ Real.exp (-‖L s‖ ^ 2 / 2)) ∧
    Integrable (fun s ↦ Real.exp (-‖L s‖ ^ 2 / 2) * ‖s‖) := by
  obtain ⟨K, hK, hA⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hK' : (0 : ℝ) < K := hK
  have h1 : ∀ s, ‖s‖ ≤ K * ‖L s‖ := fun s ↦ by
    have := hA.le_mul_dist s 0
    simpa using this
  have base : ∀ μ : ℝ, 0 < μ → Integrable (fun s : Fin k → ℝ ↦ Real.exp (-μ * ‖s‖ ^ 2)) := by
    intro μ hμ
    have h2 : Integrable (fun s : Fin k → ℝ ↦ ∏ i, Real.exp (-(μ / (k + 1)) * (s i) ^ 2)) :=
      Integrable.fintype_prod fun i ↦ integrable_exp_neg_mul_sq (by positivity)
    refine h2.mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    apply Real.exp_le_exp.2
    have h3 : ∑ i, (s i) ^ 2 ≤ (k + 1) * ‖s‖ ^ 2 := by
      calc ∑ i, (s i) ^ 2 ≤ ∑ _i : Fin k, ‖s‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have := norm_le_pi_norm s i
            rw [← sq_abs]
            gcongr
            exact this
        _ = k * ‖s‖ ^ 2 := by simp
        _ ≤ _ := by nlinarith [sq_nonneg ‖s‖]
    rw [← Finset.mul_sum]
    have h4 : μ / (k + 1) * ∑ i, (s i) ^ 2 ≤ μ / (k + 1) * ((k + 1) * ‖s‖ ^ 2) := by gcongr
    have h5 : μ / (k + 1) * ((k + 1) * ‖s‖ ^ 2) = μ * ‖s‖ ^ 2 := by field_simp
    linarith
  set μ : ℝ := 1 / (4 * K ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  have h6 : ∀ s, 2 * μ * ‖s‖ ^ 2 ≤ ‖L s‖ ^ 2 / 2 := fun s ↦ by
    have : ‖s‖ ^ 2 ≤ (K * ‖L s‖) ^ 2 := by gcongr; exact h1 s
    have e : 2 * μ * (K * ‖L s‖) ^ 2 = ‖L s‖ ^ 2 / 2 := by rw [hμ]; field_simp; ring
    rw [← e]
    gcongr
  constructor
  · refine (base μ hμ0).mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    nlinarith [h6 s, sq_nonneg ‖s‖, mul_nonneg hμ0.le (sq_nonneg ‖s‖)]
  · refine ((base μ hμ0).const_mul (1 + 1 / μ)).mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h7 : ‖s‖ ≤ (1 + 1 / μ) * Real.exp (μ * ‖s‖ ^ 2) := by
      have h8 := Real.add_one_le_exp (μ * ‖s‖ ^ 2)
      have h9 : ‖s‖ ≤ (1 + 1 / μ) * (μ * ‖s‖ ^ 2 + 1) := by
        have : (1 + 1 / μ) * (μ * ‖s‖ ^ 2 + 1) = μ * ‖s‖ ^ 2 + 1 + ‖s‖ ^ 2 + 1 / μ := by field_simp; ring
        rw [this]
        have : 0 < 1 / μ := by positivity
        nlinarith [mul_nonneg hμ0.le (sq_nonneg ‖s‖), sq_nonneg (‖s‖ - 1)]
      exact h9.trans (by gcongr)
    have h10 : Real.exp (-‖L s‖ ^ 2 / 2) ≤ Real.exp (-μ * ‖s‖ ^ 2) * Real.exp (-(μ * ‖s‖ ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      linarith [h6 s]
    calc Real.exp (-‖L s‖ ^ 2 / 2) * ‖s‖
        ≤ (Real.exp (-μ * ‖s‖ ^ 2) * Real.exp (-(μ * ‖s‖ ^ 2))) * ((1 + 1 / μ) * Real.exp (μ * ‖s‖ ^ 2)) := by
          gcongr
      _ = (1 + 1 / μ) * Real.exp (-μ * ‖s‖ ^ 2) * (Real.exp (-(μ * ‖s‖ ^ 2)) * Real.exp (μ * ‖s‖ ^ 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; simp

lemma plane_part {S : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} (hS : S.PosDef)
    (hb : 0 < b ⬝ᵥ S *ᵥ b) (c : ℝ) (a₀ : EuclideanSpace ℝ (Fin n))
    (a : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (h0 : a₀ ⬝ᵥ b = c) (hli : LinearIndependent ℝ a) (ha : ∀ i, a i ⬝ᵥ b = 0) :
    0 < ∫ t, density S (planePoint a₀ a t) ∧
      (∫ t, density S (planePoint a₀ a t))⁻¹ • ∫ t, density S (planePoint a₀ a t) • planePoint a₀ a t
        = closedForm S b c := by
  set m := closedForm S b c with hm
  have hbne : b ≠ 0 := by rintro rfl; simp at hb
  let A : (Fin (n - 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Fintype.linearCombination ℝ a
  have hAa : ∀ s, A s = ∑ i, s i • a i := fun s ↦ Fintype.linearCombination_apply ℝ a s
  have hAinj : Function.Injective A := linearIndependent_iff_injective_fintypeLinearCombination.1 hli
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hAb : ∀ s, ⟪b, A s⟫ = 0 := fun s ↦ by
    rw [hAa, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right, ← dot_eq, ha, mul_zero]
  have hmb : ⟪b, m⟫ = c := by
    rw [hm, closedForm, inner_smul_right, ← dot_mul_eq]
    field_simp
  -- the plane passes through `m`
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, A t₀ = m - a₀ := by
    have hspan : Submodule.span ℝ (Set.range a) = (ℝ ∙ b)ᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, ← dot_eq, ha]
      · have h1 := (ℝ ∙ b).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton hbne, finrank_euclideanSpace_fin] at h1
        rw [finrank_span_eq_card hli, Fintype.card_fin]
        omega
    have h2 : m - a₀ ∈ Submodule.span ℝ (Set.range a) := by
      rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hmb, ← dot_eq, h0, sub_self]
    obtain ⟨t₀, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
    exact ⟨t₀, by rw [hAa, h]⟩
  have hpt : ∀ s, planePoint a₀ a (s + t₀) = m + A s := fun s ↦ by
    have : planePoint a₀ a (s + t₀) = a₀ + A (s + t₀) := by rw [hAa]; rfl
    rw [this, map_add, ht₀]
    abel
  -- the quadratic form
  have hSi : S⁻¹.PosDef := hS.inv
  obtain ⟨B, hB⟩ := exists_root hSi.posSemidef
  have hB' : S⁻¹ = Bᵀ * B := by rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  let M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B
  have hMq : ∀ x : EuclideanSpace ℝ (Fin n), x ⬝ᵥ S⁻¹ *ᵥ x = ‖M x‖ ^ 2 := fun x ↦ by
    rw [hB', ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [M, Matrix.toLpLin_apply]
  have hMinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h1 := hSi.dotProduct_mulVec_pos (x := (x : Fin n → ℝ)) (by simpa using hne)
    rw [star_trivial, hMq, hx] at h1
    simp at h1
  have hcross : ∀ s, m ⬝ᵥ S⁻¹ *ᵥ (A s) = 0 := fun s ↦ by
    have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS.isUnit
    have hsymm : Sᵀ = S := by
      have := hS.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have h1 : (m : Fin n → ℝ) = (c / (b ⬝ᵥ S *ᵥ b)) • (S *ᵥ b) := by simp [hm, closedForm]
    rw [h1, smul_dotProduct, ← vecMul_transpose, hsymm, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ hdet, one_mulVec, dotProduct_comm (b : Fin n → ℝ) (A s), dot_eq (A s) b, hAb, smul_zero]
  have hq : ∀ s, (m + A s : EuclideanSpace ℝ (Fin n)) ⬝ᵥ S⁻¹ *ᵥ (m + A s : EuclideanSpace ℝ (Fin n))
      = m ⬝ᵥ S⁻¹ *ᵥ m + ‖M (A s)‖ ^ 2 := fun s ↦ by
    have hsymm : (S⁻¹)ᵀ = S⁻¹ := by
      have := hSi.isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have h2 : (A s) ⬝ᵥ S⁻¹ *ᵥ m = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm, hcross]
    rw [WithLp.ofLp_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross, h2, hMq (A s)]
    ring
  set C : ℝ := (√((2 * Real.pi) ^ n * S.det))⁻¹ * Real.exp (-(m ⬝ᵥ S⁻¹ *ᵥ m) / 2) with hC
  have hCpos : 0 < C := by
    have := hS.det_pos
    positivity
  let g : (Fin (n - 1) → ℝ) → ℝ := fun s ↦ Real.exp (-‖(M ∘ₗ A) s‖ ^ 2 / 2)
  have hd : ∀ s, density S (planePoint a₀ a (s + t₀)) = C * g s := fun s ↦ by
    rw [hpt, density, hq, hC, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [LinearMap.comp_apply]
    ring
  obtain ⟨hg1, hg2⟩ := gauss_int (M ∘ₗ A) (hMinj.comp hAinj)
  have hMAc : Continuous (M ∘ₗ A) := (M ∘ₗ A).continuous_of_finiteDimensional
  have hgA : Integrable (fun s ↦ g s • A s) := by
    let A' := LinearMap.toContinuousLinearMap A
    refine (hg2.const_mul ‖A'‖).mono' (by fun_prop) (ae_of_all _ fun s ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : ‖A s‖ ≤ ‖A'‖ * ‖s‖ := A'.le_opNorm s
    calc g s * ‖A s‖ ≤ g s * (‖A'‖ * ‖s‖) := by
          have : 0 ≤ g s := (Real.exp_pos _).le
          gcongr
      _ = _ := by simp only [g]; ring
  have hodd : ∫ s, g s • A s = 0 := by
    have h1 := integral_neg_eq_self (fun s ↦ g s • A s) (volume : Measure (Fin (n - 1) → ℝ))
    have h2 : ∀ s, g (-s) • A (-s) = -(g s • A s) := fun s ↦ by simp [g]
    simp only [h2, integral_neg] at h1
    have h3 : (2 : ℝ) • ∫ s, g s • A s = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hgpos : 0 < ∫ s, g s := integral_exp_pos hg1
  have hI1 : ∫ t, density S (planePoint a₀ a t) = C * ∫ s, g s := by
    rw [← integral_add_right_eq_self _ t₀]
    simp only [hd]
    exact integral_const_mul _ _
  have hI2 : ∫ t, density S (planePoint a₀ a t) • planePoint a₀ a t = (C * ∫ s, g s) • m := by
    rw [← integral_add_right_eq_self _ t₀]
    have h1 : ∀ s, density S (planePoint a₀ a (s + t₀)) • planePoint a₀ a (s + t₀)
        = C • (g s • m + g s • A s) := fun s ↦ by
      rw [hd, hpt, mul_smul, smul_add]
    simp only [h1]
    rw [integral_smul, integral_add (hg1.smul_const m) hgA, hodd, add_zero, integral_smul_const, smul_smul]
  have hpos : 0 < C * ∫ s, g s := mul_pos hCpos hgpos
  rw [hI1, hI2, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  exact ⟨hpos, rfl⟩

end OMA.P_mo_109471_c2

theorem OMA.solution : type_of% @OMA.S_mo_109471_c2.main := by
  intro n S b hS hb
  refine ⟨fun Ω _ P _ X hm hX ↦ ⟨OMA.P_mo_109471_c2.prob_part hS hb hm hX, fun c ↦
    ⟨fun ε hε ↦ OMA.P_mo_109471_c2.pos_part hS hb hm hX c ε hε, OMA.P_mo_109471_c2.lim_part hS hb hm hX c⟩⟩,
    fun hS' c a₀ a h0 hli ha ↦ OMA.P_mo_109471_c2.plane_part hS' hb c a₀ a h0 hli ha⟩
