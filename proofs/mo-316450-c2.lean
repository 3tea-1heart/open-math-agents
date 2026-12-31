import OMAStatements.S_mo_316450_c2
import Mathlib
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace OMA.P_mo_316450_c2
open OMA.S_mo_316450_c2

noncomputable def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := by
  simp only [ex, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_pos _).le

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)

lemma ex_mono {a b : ℝ} (h : a ≤ b) : ex a ≤ ex b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

@[simp] lemma ex_toReal (a : ℝ) : (ex a).toReal = Real.exp a :=
  ENNReal.toReal_ofReal (Real.exp_pos _).le

lemma ex_ne_top (a : ℝ) : ex a ≠ ⊤ := ENNReal.ofReal_ne_top

lemma meas_ex : Measurable ex := by unfold ex; fun_prop

lemma gauss_lin (b : ℝ) : ∫⁻ z, ex (b * z) ∂(gaussianReal 0 1) = ex (b ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b
  simp only [mgf, id] at h
  unfold ex
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), h]
  simp

lemma gauss_sq (s : ℝ) (hs : 2 * s < 1) :
    ∫⁻ z, ex (s * z ^ 2) ∂(gaussianReal 0 1) = ex (-(1 / 2) * Real.log (1 - 2 * s)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
      (g := fun z => ex (s * z ^ 2)) (meas_ex.comp (by fun_prop))]
  have e : ∀ z : ℝ, (gaussianPDF 0 1 * fun z => ex (s * z ^ 2)) z =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - s) * z ^ 2)) := by
    intro z
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, ex]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    · simp
    · congr 1
      simp
      ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq (by linarith)).const_mul _)
    (ae_of_all _ fun _ => by positivity), integral_const_mul, integral_gaussian, ex]
  congr 1
  have h1 : 0 < 1 - 2 * s := by linarith
  have h2 : Real.exp (-(1 / 2) * Real.log (1 - 2 * s)) = (√(1 - 2 * s))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, Real.rpow_def_of_pos h1]
    ring_nf
  rw [h2, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have : (1 / 2 - s) ≠ 0 := by linarith
  have := Real.pi_pos.ne'
  field_simp

lemma pi_prod {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∏ i, f i (z i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      ∏ i, ∫⁻ z, f i z ∂(gaussianReal 0 1) := by
  have hi : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => f i (z i))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    iIndepFun_pi (X := f) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).lintegral_comp (hf i)

lemma diag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (b : Fin n → Fin n → ℝ) (μ : Fin n → ℝ),
      (∀ v : Fin n → ℝ, v ⬝ᵥ v = ∑ i, (b i ⬝ᵥ v) ^ 2) ∧
      (∀ g : Fin n → ℝ, (∑ i, g i • (Qᵀ *ᵥ b i)) ⬝ᵥ (∑ i, g i • (Qᵀ *ᵥ b i)) =
        ∑ i, μ i * g i ^ 2) ∧
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ^ 2) ∧
      ∑ i, μ i = ∑ i, ∑ j, Q i j ^ 2 := by
  have hA : (Q * Qᵀ).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self Q
  set B := hA.eigenvectorBasis with hB
  have hbb : ∀ i j, (Qᵀ *ᵥ (B i).ofLp) ⬝ᵥ (Qᵀ *ᵥ (B j).ofLp) =
      if i = j then hA.eigenvalues j else 0 := by
    intro i j
    have h1 : (Qᵀ *ᵥ (B i).ofLp) ⬝ᵥ (Qᵀ *ᵥ (B j).ofLp) =
        (B i).ofLp ⬝ᵥ ((Q * Qᵀ) *ᵥ (B j).ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [h1, hB, hA.mulVec_eigenvectorBasis, dotProduct_smul, ← hB]
    have h2 : (B i).ofLp ⬝ᵥ (B j).ofLp = inner ℝ (B i) (B j) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [h2, B.inner_eq_ite]
    split_ifs <;> simp
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := by
    intro i
    have := hbb i i
    rw [if_pos rfl] at this
    rw [← this]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨fun i => (B i).ofLp, hA.eigenvalues, ?_, ?_, hnn, ?_, ?_⟩
  · intro v
    have h := B.sum_sq_norm_inner_right (WithLp.toLp 2 v)
    have h3 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [← h3, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  · intro g
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hbb]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  · intro i
    set w := Qᵀ *ᵥ (B i).ofLp with hw
    have hww : w ⬝ᵥ w = hA.eigenvalues i := by simpa using hbb i i
    have h4 : ‖WithLp.toLp 2 w‖ ^ 2 = hA.eigenvalues i := by
      rw [← hww, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have h5 : inner ℝ (B i) (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (WithLp.toLp 2 w)) =
        hA.eigenvalues i := by
      rw [← hww]
      have : w ⬝ᵥ w = (B i).ofLp ⬝ᵥ (Q *ᵥ w) := by
        calc w ⬝ᵥ w = (Qᵀ *ᵥ (B i).ofLp) ⬝ᵥ w := rfl
          _ = ((B i).ofLp ᵥ* Q) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
          _ = _ := (Matrix.dotProduct_mulVec _ _ _).symm
      rw [this]
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have h6 : hA.eigenvalues i ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖WithLp.toLp 2 w‖ := by
      rw [← h5]
      refine (real_inner_le_norm _ _).trans ?_
      rw [B.norm_eq_one, one_mul]
      exact ContinuousLinearMap.le_opNorm _ _
    have h7 := norm_nonneg (WithLp.toLp 2 w)
    have h8 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Q)
    rw [← h4] at h6 ⊢
    rcases h7.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero]; positivity
    · have : ‖WithLp.toLp 2 w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ := by nlinarith
      gcongr
  · have h := hA.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h]
    simp [Matrix.trace, Matrix.mul_apply, sq]

lemma vec_sg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {x : Ω → Fin n → ℝ} {k : ℝ≥0} (hx : AEMeasurable x P)
    (h : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ x ω) (k ^ 2) P)
    (u : Fin n → ℝ) :
    ∫⁻ v, ex (u ⬝ᵥ v) ∂(P.map x) ≤ ex ((k : ℝ) ^ 2 * (u ⬝ᵥ u) / 2) := by
  have m0 : Measurable fun v : Fin n → ℝ => u ⬝ᵥ v := by
    simp only [dotProduct]
    fun_prop
  have m1 : Measurable fun v : Fin n → ℝ => ex (u ⬝ᵥ v) := meas_ex.comp m0
  rw [lintegral_map' m1.aemeasurable hx]
  have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rcases hnn.eq_or_lt with h0 | h0
  · have : u = 0 := dotProduct_self_eq_zero.1 h0.symm
    subst this
    simp [ex]
  · set r := √(u ⬝ᵥ u) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hr2 : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt h0.le
    have hu : (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, ← hr2, smul_eq_mul, smul_eq_mul]
      field_simp
    have hs := h _ hu
    have h1 := hs.mgf_le r
    have h2 := hs.integrable_exp_mul r
    have e : ∀ ω, u ⬝ᵥ x ω = r * ((r⁻¹ • u) ⬝ᵥ x ω) := by
      intro ω
      rw [smul_dotProduct, smul_eq_mul]
      field_simp
    simp only [mgf] at h1
    simp only [e, ex]
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
    rw [← hr2]
    push_cast
    rfl

lemma log_aux {u r : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hr : 0 < r) (hr1 : r < 1) :
    -(1 / 2) * Real.log (1 - u) ≤ u / r * (-(1 / 2) * Real.log (1 - r)) := by
  have h := rpow_one_add_le_one_add_mul_self (s := -r) (by linarith) (p := u / r)
    (by positivity) ((div_le_one hr).2 hur)
  have e : 1 + u / r * -r = 1 - u := by field_simp; ring
  rw [e] at h
  have h1 : 0 < 1 + -r := by linarith
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos h1 _) h
  rw [Real.log_rpow h1] at h2
  have e2 : 1 + -r = 1 - r := by ring
  rw [e2] at h2
  linarith

lemma meas_bil {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ (Q *ᵥ p.2) := by
  simp only [dotProduct, mulVec]
  fun_prop

lemma mgf_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {x y : Ω → Fin n → ℝ} {k : ℝ≥0} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hind : IndepFun x y P)
    (hsx : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ x ω) (k ^ 2) P)
    (hsy : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ y ω) (k ^ 2) P)
    (l a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hl : l ^ 2 * (k : ℝ) ^ 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ^ 2 ≤ a ^ 2) :
    ∫⁻ ω, ex (l * (x ω ⬝ᵥ (Q *ᵥ y ω))) ∂P ≤
      ex (l ^ 2 * (k : ℝ) ^ 4 * (∑ i, ∑ j, Q i j ^ 2) / a ^ 2 *
        (-(1 / 2) * Real.log (1 - a ^ 2))) := by
  obtain ⟨b, μ, hb, hg, h0, hL, hF⟩ := diag Q
  have := Measure.isProbabilityMeasure_map hx
  have := Measure.isProbabilityMeasure_map hy
  have hmap : P.map (fun ω => (x ω, y ω)) = (P.map x).prod (P.map y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hx hy).1 hind
  have m1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => ex (l * (p.1 ⬝ᵥ (Q *ᵥ p.2))) :=
    meas_ex.comp ((meas_bil Q).const_mul l)
  have ha2 : a ^ 2 < 1 := by nlinarith
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1 with hγ
  have m2 : Measurable (Function.uncurry fun (v g : Fin n → ℝ) =>
      ex ((((k : ℝ) * l) • ∑ i, g i • (Qᵀ *ᵥ b i)) ⬝ᵥ v)) := by
    refine meas_ex.comp ?_
    simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    fun_prop
  have hu : ∀ i, 0 ≤ l ^ 2 * (k : ℝ) ^ 4 * μ i ∧ l ^ 2 * (k : ℝ) ^ 4 * μ i ≤ a ^ 2 := fun i =>
    ⟨mul_nonneg (by positivity) (h0 i),
      (mul_le_mul_of_nonneg_left (hL i) (by positivity)).trans hl⟩
  calc ∫⁻ ω, ex (l * (x ω ⬝ᵥ (Q *ᵥ y ω))) ∂P
      = ∫⁻ p, ex (l * (p.1 ⬝ᵥ (Q *ᵥ p.2))) ∂(P.map (fun ω => (x ω, y ω))) :=
        (lintegral_map' m1.aemeasurable (hx.prodMk hy)).symm
    _ = ∫⁻ v, ∫⁻ u, ex (l * (u ⬝ᵥ (Q *ᵥ v))) ∂(P.map x) ∂(P.map y) := by
        rw [hmap, lintegral_prod_symm' _ m1]
    _ ≤ ∫⁻ v, ex ((k : ℝ) ^ 2 * ((l • (Q *ᵥ v)) ⬝ᵥ (l • (Q *ᵥ v))) / 2) ∂(P.map y) := by
        refine lintegral_mono fun v => ?_
        refine le_trans (le_of_eq ?_) (vec_sg hx hsx (l • (Q *ᵥ v)))
        refine lintegral_congr fun u => ?_
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm u]
    _ = ∫⁻ v, ∫⁻ g, ex ((((k : ℝ) * l) • ∑ i, g i • (Qᵀ *ᵥ b i)) ⬝ᵥ v) ∂γ ∂(P.map y) := by
        refine lintegral_congr fun v => ?_
        have e1 : (k : ℝ) ^ 2 * ((l • (Q *ᵥ v)) ⬝ᵥ (l • (Q *ᵥ v))) / 2 =
            ∑ i, ((k : ℝ) * l * (b i ⬝ᵥ (Q *ᵥ v))) ^ 2 / 2 := by
          rw [smul_dotProduct, dotProduct_smul, hb (Q *ᵥ v), smul_eq_mul, smul_eq_mul,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e1, ex_sum]
        simp only [← gauss_lin]
        rw [← pi_prod (fun i z => ex ((k : ℝ) * l * (b i ⬝ᵥ (Q *ᵥ v)) * z))
          (fun i => meas_ex.comp (by fun_prop))]
        refine lintegral_congr fun g => ?_
        rw [← ex_sum]
        congr 1
        rw [smul_dotProduct, sum_dotProduct, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, smul_eq_mul]
        ring
    _ = ∫⁻ g, ∫⁻ v, ex ((((k : ℝ) * l) • ∑ i, g i • (Qᵀ *ᵥ b i)) ⬝ᵥ v) ∂(P.map y) ∂γ :=
        lintegral_lintegral_swap m2.aemeasurable
    _ ≤ ∫⁻ g, ∏ i, ex ((l ^ 2 * (k : ℝ) ^ 4 * μ i / 2) * g i ^ 2) ∂γ := by
        refine lintegral_mono fun g => ?_
        refine (vec_sg hy hsy _).trans (le_of_eq ?_)
        rw [← ex_sum]
        congr 1
        rw [smul_dotProduct, dotProduct_smul, hg, smul_eq_mul, smul_eq_mul,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∏ i, ex (-(1 / 2) * Real.log (1 - 2 * (l ^ 2 * (k : ℝ) ^ 4 * μ i / 2))) := by
        rw [pi_prod (fun i z => ex ((l ^ 2 * (k : ℝ) ^ 4 * μ i / 2) * z ^ 2))
          (fun i => meas_ex.comp (by fun_prop))]
        refine Finset.prod_congr rfl fun i _ => gauss_sq _ ?_
        have := (hu i).2
        linarith
    _ ≤ _ := by
        rw [← ex_sum]
        apply ex_mono
        rw [← hF, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := log_aux (hu i).1 (hu i).2 (by positivity) ha2
        have e : 2 * (l ^ 2 * (k : ℝ) ^ 4 * μ i / 2) = l ^ 2 * (k : ℝ) ^ 4 * μ i := by ring
        rw [e]
        exact h

lemma chern {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {l t B : ℝ} (hl : 0 ≤ l) (h : ∫⁻ ω, ex (l * Z ω) ∂P ≤ ex B) :
    P {ω | t ≤ Z ω} ≤ ex (B - l * t) := by
  have h1 := mul_meas_ge_le_lintegral₀ (meas_ex.comp_aemeasurable (hZ.const_mul l)) (ex (l * t))
  have h2 : P {ω | t ≤ Z ω} ≤ P {ω | ex (l * t) ≤ ex (l * Z ω)} :=
    measure_mono fun ω hω => ex_mono (mul_le_mul_of_nonneg_left hω hl)
  have h3 : ex (-(l * t)) * ex (l * t) = 1 := by rw [← ex_add]; simp [ex]
  calc P {ω | t ≤ Z ω} = ex (-(l * t)) * (ex (l * t) * P {ω | t ≤ Z ω}) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ex (-(l * t)) * ex B := by
        gcongr
        exact (mul_le_mul_right h2 _).trans (h1.trans h)
    _ = ex (B - l * t) := by rw [← ex_add]; ring_nf

lemma choose_l {c₁ c₂ a k F L t : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (ha : 0 < a) (ha1 : a < 1)
    (hk : 0 < k) (hF : 0 < F) (hL : 0 < L) (ht : 0 ≤ t)
    (hc : c₂ ^ 2 ≤ a * c₂ + c₁ / 2 * Real.log (1 - a ^ 2)) :
    ∃ l : ℝ, 0 ≤ l ∧ l ^ 2 * k ^ 4 * L ^ 2 ≤ a ^ 2 ∧
      l ^ 2 * k ^ 4 * F / a ^ 2 * (-(1 / 2) * Real.log (1 - a ^ 2)) - l * t ≤
        -min (c₁ * (t ^ 2 / (k ^ 4 * F))) (c₂ * (t / (k ^ 2 * L))) := by
  have hG : 0 ≤ -(1 / 2) * Real.log (1 - a ^ 2) := by
    have := Real.log_nonpos (x := 1 - a ^ 2) (by nlinarith) (by nlinarith)
    linarith
  set G := -(1 / 2) * Real.log (1 - a ^ 2) with hGd
  have hc' : c₁ * G - a * c₂ ≤ -c₂ ^ 2 := by rw [hGd]; linarith
  rcases le_total (t * L * c₁) (c₂ * F * k ^ 2) with h | h
  · refine ⟨a * t * c₁ / (c₂ * F * k ^ 4), by positivity, ?_, ?_⟩
    · have e : (a * t * c₁ / (c₂ * F * k ^ 4)) ^ 2 * k ^ 4 * L ^ 2 =
          a ^ 2 * (t * L * c₁ / (c₂ * F * k ^ 2)) ^ 2 := by field_simp
      rw [e]
      have : t * L * c₁ / (c₂ * F * k ^ 2) ≤ 1 := (div_le_one (by positivity)).2 h
      have h0 : 0 ≤ t * L * c₁ / (c₂ * F * k ^ 2) := by positivity
      have : (t * L * c₁ / (c₂ * F * k ^ 2)) ^ 2 ≤ 1 := pow_le_one₀ h0 this
      exact mul_le_of_le_one_right (sq_nonneg a) this
    · refine le_trans ?_ (neg_le_neg (min_le_left _ _))
      have e : (a * t * c₁ / (c₂ * F * k ^ 4)) ^ 2 * k ^ 4 * F / a ^ 2 * G -
          a * t * c₁ / (c₂ * F * k ^ 4) * t =
          (t ^ 2 * c₁ / (F * k ^ 4 * c₂ ^ 2)) * (c₁ * G - a * c₂) := by
        field_simp
      have e2 : -(c₁ * (t ^ 2 / (k ^ 4 * F))) =
          (t ^ 2 * c₁ / (F * k ^ 4 * c₂ ^ 2)) * (-c₂ ^ 2) := by field_simp
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
  · refine ⟨a / (k ^ 2 * L), by positivity, le_of_eq (by field_simp), ?_⟩
    refine le_trans ?_ (neg_le_neg (min_le_right _ _))
    have e : (a / (k ^ 2 * L)) ^ 2 * k ^ 4 * F / a ^ 2 * G - a / (k ^ 2 * L) * t =
        (c₂ * F * k ^ 2 * G - a * t * L * c₂) / (k ^ 2 * L ^ 2 * c₂) := by field_simp
    have e2 : -(c₂ * (t / (k ^ 2 * L))) = (t * L * (-c₂ ^ 2)) / (k ^ 2 * L ^ 2 * c₂) := by
      field_simp
    rw [e, e2]
    have i1 := mul_le_mul_of_nonneg_right h hG
    have i2 := mul_le_mul_of_nonneg_left hc' (mul_nonneg ht hL.le)
    gcongr
    linarith

lemma wide_of {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂)
    (h : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2)) :
    WideBound c₁ c₂ := by
  obtain ⟨a, ha, ha1, hc⟩ := h
  intro Ω _ P _ n x y k Q hx hy hind hk hQ hsx hsy t ht
  have hF : 0 < ∑ i, ∑ j, Q i j ^ 2 := by
    obtain ⟨i, j, hij⟩ : ∃ i j, Q i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hQ (by ext i j; simpa using hcon i j)
    have hp : 0 < Q i j ^ 2 := by positivity
    calc 0 < Q i j ^ 2 := hp
      _ ≤ ∑ j, Q i j ^ 2 :=
        Finset.single_le_sum (f := fun j => Q i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, Q i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hL : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hQ (by simpa using h0)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨l, hl0, hl1, hl2⟩ := choose_l h1 h2 ha ha1 hk' hF hL ht hc
  have mS : AEMeasurable (fun ω => x ω ⬝ᵥ (Q *ᵥ y ω)) P :=
    (meas_bil Q).comp_aemeasurable (hx.prodMk hy)
  have b1 := chern (t := t) mS hl0 (mgf_bound Q hx hy hind hsx hsy l a ha ha1 hl1)
  have b2 := chern (t := t) (l := l) (Z := fun ω => -(x ω ⬝ᵥ (Q *ᵥ y ω)))
    (B := l ^ 2 * (k : ℝ) ^ 4 * (∑ i, ∑ j, Q i j ^ 2) / a ^ 2 *
        (-(1 / 2) * Real.log (1 - a ^ 2))) mS.neg hl0 (by
      have := mgf_bound Q hx hy hind hsx hsy (-l) a ha ha1 (by rw [neg_sq]; exact hl1)
      rw [neg_sq] at this
      simpa only [mul_neg, neg_mul] using this)
  have b3 : P {ω | t ≤ |x ω ⬝ᵥ (Q *ᵥ y ω)|} ≤ ENNReal.ofReal (hwBound c₁ c₂ k Q t) := by
    calc P {ω | t ≤ |x ω ⬝ᵥ (Q *ᵥ y ω)|}
        ≤ P ({ω | t ≤ x ω ⬝ᵥ (Q *ᵥ y ω)} ∪ {ω | t ≤ -(x ω ⬝ᵥ (Q *ᵥ y ω))}) :=
          measure_mono fun ω hω => by
            rcases le_abs.1 (show t ≤ |x ω ⬝ᵥ (Q *ᵥ y ω)| from hω) with h | h
            · exact Or.inl h
            · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (b1.trans (ex_mono hl2)) (b2.trans (ex_mono hl2))
      _ = _ := by
        rw [hwBound, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        rfl
  exact ENNReal.toReal_le_of_le_ofReal (by unfold hwBound; positivity) b3

lemma narrow_of_wide {c₁ c₂ : ℝ} (h : WideBound c₁ c₂) : NarrowBound c₁ c₂ := by
  intro Ω _ P _ n x y k Q hind _ hk hQ _ hix hiy hsx hsy t ht
  have key : ∀ z : Ω → Fin n → ℝ, iIndepFun (fun i ω => z ω i) P →
      (∀ i, HasSubgaussianMGF (fun ω => z ω i) (k ^ 2) P) →
      ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ z ω) (k ^ 2) P := by
    intro z hiz hsz u hu
    have h1 : iIndepFun (fun i ω => u i * z ω i) P :=
      hiz.comp (fun i r => u i * r) (fun i => by fun_prop)
    have h2 := HasSubgaussianMGF.sum_of_iIndepFun h1 (s := Finset.univ)
      (fun i _ => (hsz i).const_mul (u i))
    convert h2 using 1
    · rfl
    · ext
      rw [NNReal.coe_sum]
      have hu' : ∑ i, u i * u i = 1 := hu
      calc ((k ^ 2 : ℝ≥0) : ℝ) = ∑ i, u i * u i * (k : ℝ) ^ 2 := by
            rw [← Finset.sum_mul, hu', one_mul, NNReal.coe_pow]
        _ = _ := Finset.sum_congr rfl fun i _ => by
            change u i * u i * (k : ℝ) ^ 2 = u i ^ 2 * (k : ℝ) ^ 2
            ring
  exact h Ω _ P inferInstance n x y k Q (aemeasurable_pi_iff.2 fun i => (hsx i).aemeasurable)
    (aemeasurable_pi_iff.2 fun i => (hsy i).aemeasurable) hind hk hQ (key x hix hsx)
    (key y hiy hsy) t ht

noncomputable abbrev gm (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma gauss_mgf (n : ℕ) (l : ℝ) (hl : l ^ 2 < 1) :
    ∫⁻ p, ex (l * (p.1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.2))) ∂((gm n).prod (gm n)) =
      ex (n * (-(1 / 2) * Real.log (1 - l ^ 2))) := by
  have m1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ex (l * (p.1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.2))) :=
    meas_ex.comp ((meas_bil 1).const_mul l)
  rw [lintegral_prod_symm' _ m1]
  have e : ∀ v : Fin n → ℝ,
      ∫⁻ u, ex (l * (u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v))) ∂(gm n) =
        ∏ i, ex ((l ^ 2 / 2) * v i ^ 2) := by
    intro v
    have e1 : ∀ u : Fin n → ℝ, ex (l * (u ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v))) =
        ∏ i, ex ((l * v i) * u i) := by
      intro u
      rw [← ex_sum, Matrix.one_mulVec, dotProduct, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    rw [pi_prod (fun i z => ex ((l * v i) * z)) (fun i => meas_ex.comp (by fun_prop))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gauss_lin]
    congr 1
    ring
  simp only [e]
  rw [pi_prod (fun _ z => ex ((l ^ 2 / 2) * z ^ 2)) (fun i => meas_ex.comp (by fun_prop))]
  rw [Finset.prod_congr rfl fun i _ => gauss_sq (l ^ 2 / 2) (by linarith), ← ex_sum]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 4
  ring

lemma sub_of_mp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (h : MeasurePreserving Z P (gaussianReal 0 1)) :
    HasSubgaussianMGF Z ((1 : ℝ≥0) ^ 2) P where
  integrable_exp_mul t :=
    h.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  mgf_le t := by
    rw [mgf_gaussianReal h.map_eq t]
    simp

lemma gauss_tail {c₁ c₂ : ℝ} (h : NarrowBound c₁ c₂) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    ((gm n).prod (gm n)) {p | t ≤ |p.1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.2)|} ≤
      ENNReal.ofReal (2 * Real.exp (-min (c₁ * (t ^ 2 / n)) (c₂ * t))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hf : ∀ i : Fin n, MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i)
      ((gm n).prod (gm n)) (gaussianReal 0 1) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).comp measurePreserving_fst
  have hs : ∀ i : Fin n, MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i)
      ((gm n).prod (gm n)) (gaussianReal 0 1) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).comp measurePreserving_snd
  have hfm : ((gm n).prod (gm n)).map (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → _) = gm n :=
    measurePreserving_fst.map_eq
  have hsm : ((gm n).prod (gm n)).map (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → _) = gm n :=
    measurePreserving_snd.map_eq
  have key := h ((Fin n → ℝ) × (Fin n → ℝ)) inferInstance ((gm n).prod (gm n)) inferInstance n
    Prod.fst Prod.snd 1 1
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, by rw [hfm, hsm]⟩
    one_pos one_ne_zero Matrix.isSymm_one
    (by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).measurable.aemeasurable)]
      simp only [(hf _).map_eq]
      exact hfm)
    (by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hs i).measurable.aemeasurable)]
      simp only [(hs _).map_eq]
      exact hsm)
    (fun i => sub_of_mp (hf i)) (fun i => sub_of_mp (hs i)) t ht
  have e : hwBound c₁ c₂ ((1 : ℝ≥0) : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) t =
      2 * Real.exp (-min (c₁ * (t ^ 2 / n)) (c₂ * t)) := by
    have e1 : ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = n := by
      simp [Matrix.one_apply]
    have e2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
      rw [map_one, norm_one]
    rw [hwBound, e1, e2]
    simp
  rw [e] at key
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal key

lemma tilt (n : ℕ) {c₁ c₂ a e s s' A : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : NarrowBound c₁ c₂) (hn : 0 < n)
    (ha1 : a ^ 2 < 1) (h1 : (a + e) ^ 2 < 1) (h2 : (a - e) ^ 2 < 1)
    (hA : A = min (c₁ * s ^ 2) (c₂ * s)) :
    Real.exp (n * (-(1 / 2) * Real.log (1 - a ^ 2))) ≤
      2 * Real.exp (n * (a * s' - A)) +
      Real.exp (n * (-(1 / 2) * Real.log (1 - (a + e) ^ 2) - e * s')) +
      Real.exp (n * (-(1 / 2) * Real.log (1 - (a - e) ^ 2) + e * s)) := by
  set S : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => p.1 ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p.2) with hS
  have mS : Measurable S := meas_bil 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := gauss_tail h n hn (n * s) (by positivity)
  set B := {p | n * s ≤ |S p|} with hB
  have mB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have pt : ∀ p, ex (a * S p) ≤ B.indicator (fun _ => ex (n * (a * s'))) p +
      ex (-(n * (e * s'))) * ex ((a + e) * S p) + ex (n * (e * s)) * ex ((a - e) * S p) := by
    intro p
    rw [← ex_add, ← ex_add]
    by_cases c1 : n * s ≤ S p
    · by_cases c2 : S p ≤ n * s'
      · have : p ∈ B := c1.trans (le_abs_self _)
        rw [Set.indicator_of_mem this]
        refine le_trans (ex_mono ?_) (le_self_add.trans le_self_add)
        have := mul_le_mul_of_nonneg_left c2 ha
        linarith
      · push Not at c2
        refine le_trans (ex_mono ?_) (le_add_self.trans le_self_add)
        have := mul_le_mul_of_nonneg_left c2.le he
        linarith
    · push Not at c1
      refine le_trans (ex_mono ?_) le_add_self
      have := mul_le_mul_of_nonneg_left c1.le he
      linarith
  have hI := lintegral_mono (μ := (gm n).prod (gm n)) pt
  have mm : ∀ c d : ℝ, Measurable fun p => ex c * ex (d * S p) := fun c d =>
    (meas_ex.comp (mS.const_mul d)).const_mul _
  have M : ∀ d : ℝ, Measurable fun p => ex (d * S p) := fun d => meas_ex.comp (mS.const_mul d)
  have G : ∀ d : ℝ, d ^ 2 < 1 → ∫⁻ p, ex (d * S p) ∂((gm n).prod (gm n)) =
      ex (n * (-(1 / 2) * Real.log (1 - d ^ 2))) := gauss_mgf n
  rw [lintegral_add_right _ (mm _ _), lintegral_add_right _ (mm _ _),
    lintegral_const_mul _ (M (a + e)), lintegral_const_mul _ (M (a - e)),
    lintegral_indicator_const mB, G a ha1, G _ h1, G _ h2,
    ← ex_add, ← ex_add] at hI
  have hmin : min (c₁ * ((n * s) ^ 2 / n)) (c₂ * (n * s)) = n * A := by
    rw [hA, mul_min_of_nonneg _ _ hn'.le]
    congr 1
    · field_simp
    · ring
  rw [hmin] at ht
  have hJ : ex (n * (a * s')) * ((gm n).prod (gm n)) B ≤
      ENNReal.ofReal (2 * Real.exp (n * (a * s' - A))) := by
    refine (mul_le_mul_right ht _).trans (le_of_eq ?_)
    rw [ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hK := hI.trans (add_le_add_left (add_le_add_left hJ _) _)
  unfold ex at hK
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hK
  convert hK using 3
  · congr 1; ring
  · ring

lemma cond_of {c₁ c₂ : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (h : NarrowBound c₁ c₂) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2) := by
  set u := c₂ / c₁ with hu
  have hu0 : 0 < u := by positivity
  have hcu : c₂ = c₁ * u := by rw [hu]; field_simp
  obtain ⟨a, ha0, ha1, hau⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a = u * (1 - a ^ 2) := by
    have hr : √(1 + 4 * u ^ 2) ^ 2 = 1 + 4 * u ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 := Real.sqrt_nonneg (1 + 4 * u ^ 2)
    set r := √(1 + 4 * u ^ 2)
    refine ⟨(r - 1) / (2 * u), ?_, ?_, ?_⟩
    · have : 1 < r := 
        lt_of_pow_lt_pow_left₀ 2 hr0 (by rw [hr]; have := sq_pos_of_pos hu0; linarith)
      exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]
      have : r < 1 + 2 * u := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hr]; linarith)
      linarith
    · field_simp
      nlinarith
  refine ⟨a, ha0, ha1, ?_⟩
  by_contra hcon
  push Not at hcon
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  set Λ : ℝ → ℝ := fun l => -(1 / 2) * Real.log (1 - l ^ 2) with hΛ
  have hd : HasDerivAt Λ u a := by
    have d1 : HasDerivAt (fun l : ℝ => 1 - l ^ 2) (-(2 * a)) a := by
      simpa using (hasDerivAt_pow 2 a).const_sub 1
    have d2 := (d1.log ha2.ne').const_mul (-(1 / 2))
    refine (show HasDerivAt Λ _ a from d2).congr_deriv ?_
    have e0 : -(1 / 2) * (-(2 * a) / (1 - a ^ 2)) = a / (1 - a ^ 2) := by ring
    rw [e0, div_eq_iff ha2.ne']
    exact hau
  have hgap : a * u - c₁ * u ^ 2 < Λ a := by
    have : c₁ * (a * u - c₁ * u ^ 2) < c₁ * Λ a := by
      rw [hcu] at hcon
      simp only [hΛ]
      linarith
    exact lt_of_mul_lt_mul_left this h1.le
  obtain ⟨d, hd0, hd1, hdgap⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2 < Λ a := by
    have hc : Continuous fun d : ℝ => a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2 := by fun_prop
    have e1 : ∀ᶠ d in nhds (0 : ℝ), a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2 < Λ a := by
      refine hc.continuousAt.eventually_lt_const ?_
      simpa using hgap
    have e2 : ∀ᶠ d in nhds (0 : ℝ), d < 1 := eventually_lt_nhds one_pos
    obtain ⟨d, ⟨hx, hy⟩, hz⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨d, hz, hy, hx⟩
  obtain ⟨e, he0, he1, he2, he3, he4⟩ : ∃ e : ℝ, 0 < e ∧ (a + e) ^ 2 < 1 ∧ (a - e) ^ 2 < 1 ∧
      Λ (a + e) - Λ a - e * u ≤ u * d / 2 * e ∧ Λ (a - e) - Λ a + e * u ≤ u * d / 2 * e := by
    have o := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def (c := u * d / 2) (by positivity)
    have o' : ∀ᶠ h in nhds (0 : ℝ), ‖Λ (a + -h) - Λ a - (-h) • u‖ ≤ u * d / 2 * ‖-h‖ := by
      have : Filter.Tendsto (fun h : ℝ => -h) (nhds 0) (nhds 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact this.eventually o
    have q1 : ∀ᶠ h in nhds (0 : ℝ), (a + h) ^ 2 < 1 := by
      have : Continuous fun h : ℝ => (a + h) ^ 2 := by fun_prop
      refine this.continuousAt.eventually_lt_const ?_
      simp only [add_zero]
      linarith
    have q2 : ∀ᶠ h in nhds (0 : ℝ), (a - h) ^ 2 < 1 := by
      have : Continuous fun h : ℝ => (a - h) ^ 2 := by fun_prop
      refine this.continuousAt.eventually_lt_const ?_
      simp only [sub_zero]
      linarith
    obtain ⟨e, ⟨x1, x2, x3, x4⟩, hz⟩ := (((o.and (o'.and (q1.and q2))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hz' : 0 < e := hz
    refine ⟨e, hz', x3, x4, ?_, ?_⟩
    · have := (le_abs_self _).trans x1
      rwa [Real.norm_of_nonneg hz'.le, smul_eq_mul] at this
    · have := (le_abs_self _).trans x2
      rw [norm_neg, Real.norm_of_nonneg hz'.le, smul_eq_mul, ← sub_eq_add_neg] at this
      linarith
  set η := min (Λ a - (a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2)) (e * u * d / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 := min_le_left (Λ a - (a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2)) (e * u * d / 2)
  have hη2 := min_le_right (Λ a - (a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2)) (e * u * d / 2)
  rw [← hη] at hη1 hη2
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / η)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 4 < n * η := (div_lt_iff₀ hη0).1 hn
  have hud : 0 < u * (1 - d) := mul_pos hu0 (by linarith)
  have hmin : c₁ * (u * (1 - d)) ^ 2 = min (c₁ * (u * (1 - d)) ^ 2) (c₂ * (u * (1 - d))) := by
    refine (min_eq_left ?_).symm
    rw [hcu, sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hud.le
    refine mul_le_mul_of_nonneg_left ?_ h1.le
    nlinarith
  have T := tilt n (s := u * (1 - d)) (s' := u * (1 + d)) hud.le ha0.le he0.le h
    (by exact_mod_cast hn0) (by linarith) he1 he2 hmin
  have t1 : Real.exp (n * (a * (u * (1 + d)) - c₁ * (u * (1 - d)) ^ 2)) ≤
      Real.exp (n * (Λ a - η)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
  have t2 : Real.exp (n * (Λ (a + e) - e * (u * (1 + d)))) ≤ Real.exp (n * (Λ a - η)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
  have t3 : Real.exp (n * (Λ (a - e) + e * (u * (1 - d)))) ≤ Real.exp (n * (Λ a - η)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
  have T' : Real.exp (n * Λ a) ≤ 2 * Real.exp (n * (Λ a - η)) + Real.exp (n * (Λ a - η)) +
      Real.exp (n * (Λ a - η)) :=
    T.trans (add_le_add (add_le_add (by linarith) t2) t3)
  have e5 : Real.exp (n * Λ a) = Real.exp (n * η) * Real.exp (n * (Λ a - η)) := by
    rw [← Real.exp_add]; ring_nf
  have e6 := Real.add_one_le_exp (n * η)
  have e7 := Real.exp_pos (n * (Λ a - η))
  rw [e5] at T'
  have e8 := mul_le_mul_of_nonneg_right e6 e7.le
  have e9 := mul_lt_mul_of_pos_right hn1 e7
  linarith

lemma golden : ∃ a : ℝ, a = (√5 - 1) / 2 ∧ 0 < a ∧ a < 1 ∧ a ^ 2 = 1 - a := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 5
  exact ⟨_, rfl, by nlinarith, by nlinarith, by nlinarith⟩

lemma best {R : ℝ → ℝ → Prop} (hR : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → (R c₁ c₂ ↔
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2))) :
    IsGreatest {c : ℝ | 0 < c ∧ R c c} ((√5 - 1) / 2 + 1 / 2 * Real.log ((√5 - 1) / 2)) := by
  obtain ⟨a, ha, ha0, ha1, ha2⟩ := golden
  rw [← ha]
  have hpos : 0 < a + 1 / 2 * Real.log a := by
    have h1 := Real.one_sub_inv_le_log_of_pos ha0
    have h2 : a⁻¹ = 1 + a := by
      field_simp
      linarith
    rw [h2] at h1
    linarith
  constructor
  · refine ⟨hpos, (hR _ _ hpos hpos).2 ⟨a, ha0, ha1, le_of_eq ?_⟩⟩
    have : 1 - a ^ 2 = a := by linarith
    rw [this]
    ring
  · rintro c ⟨hc, hcR⟩
    obtain ⟨l, hl0, hl1, hl⟩ := (hR c c hc hc).1 hcR
    have h1 : c ≤ l + 1 / 2 * Real.log (1 - l ^ 2) := by
      have : c * c ≤ c * (l + 1 / 2 * Real.log (1 - l ^ 2)) := by linarith
      exact le_of_mul_le_mul_left this hc
    have hl2 : 0 < 1 - l ^ 2 := by nlinarith
    have h2 := Real.log_le_sub_one_of_pos (div_pos hl2 ha0)
    rw [Real.log_div hl2.ne' ha0.ne'] at h2
    have h3 : (1 - l ^ 2) / a - 1 ≤ 2 * (a - l) := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha0]
      nlinarith [sq_nonneg (a - l)]
    linarith

end OMA.P_mo_316450_c2

open OMA.P_mo_316450_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_316450_c2.main := by
  have hW : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → (OMA.S_mo_316450_c2.WideBound c₁ c₂ ↔
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2)) :=
    fun c₁ c₂ h1 h2 => ⟨fun h => cond_of h1 h2 (narrow_of_wide h), wide_of h1 h2⟩
  have hN : ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → (OMA.S_mo_316450_c2.NarrowBound c₁ c₂ ↔
      ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2)) :=
    fun c₁ c₂ h1 h2 => ⟨cond_of h1 h2, fun h => narrow_of_wide (wide_of h1 h2 h)⟩
  exact ⟨⟨best hW, best hN⟩, fun c₁ c₂ h1 h2 => ⟨hW c₁ c₂ h1 h2, hN c₁ c₂ h1 h2⟩⟩
