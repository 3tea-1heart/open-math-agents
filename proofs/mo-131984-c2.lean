import OMAStatements.S_mo_131984_c2

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_131984_c2
open scoped ComplexOrder

namespace WeightedTrace

variable {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ} {b v : ℝ}

private lemma gram_injective (hA : A.rank = K) : Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, ← A.rank_eq_finrank_span_cols, hA]

private lemma positive_gram (hA : A.rank = K) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    (wgram A d).PosDef := by
  have hD : (diagonal (fun i => (d i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hd i))
  exact hD.conjTranspose_mul_mul_same (gram_injective hA)

private lemma gram_const (A : Matrix (Fin N) (Fin K) ℂ) (x : ℝ) :
    wgram A (fun _ => x) = (x : ℂ) • (Aᴴ * A) := by
  rw [wgram, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private lemma scalar_case (hA : A.rank = K) {x : ℝ} (hx : x ≠ 0) :
    IsUnit (wgram A (fun _ => x)) ∧ tr A (fun _ => x) = ((K / x : ℝ) : ℂ) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.conjTranspose_mul_self A (gram_injective hA)).isUnit
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hi : ((x : ℂ)⁻¹ • (Aᴴ * A)⁻¹) * wgram A (fun _ => x) = 1 := by
    rw [gram_const, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hx',
      Matrix.nonsing_inv_mul _ hu]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hi), ?_⟩
  rw [tr, Matrix.inv_eq_left_inv hi, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

-- 对差矩阵配方，再用 A 作合同变换，取迹得到逆矩阵的仿射下界。
private lemma tangent (hA : A.rank = K) (b : ℝ) {W : Matrix (Fin K) (Fin K) ℂ}
    (hW : W.PosDef) :
    2 * b * K ≤ b ^ 2 * (trace (W⁻¹ * (Aᴴ * A))).re +
      (trace ((Aᴴ * A)⁻¹ * W)).re := by
  let G := Aᴴ * A
  have hG : G.PosDef := Matrix.PosDef.conjTranspose_mul_self A (gram_injective hA)
  have uG := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have uW := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  let D := b • W⁻¹ - G⁻¹
  have hd : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      hW.inv.isHermitian.eq, hG.inv.isHermitian.eq]
  have ht := ((hW.posSemidef.conjTranspose_mul_mul_same D).mul_mul_conjTranspose_same A).trace_nonneg
  rw [Matrix.mul_assoc A, Matrix.trace_mul_comm A, Matrix.mul_assoc _ Aᴴ A] at ht
  change 0 ≤ trace (Dᴴ * W * D * G) at ht
  have hcross : G⁻¹ * W * (W⁻¹ * G) = 1 := by
    rw [← Matrix.mul_assoc, W.mul_nonsing_inv_cancel_right _ uW, G.nonsing_inv_mul uG]
  rw [hd, Matrix.mul_assoc _ D G] at ht
  have hr := (Complex.nonneg_iff.mp ht).1
  simp only [D, Matrix.sub_mul, Matrix.smul_mul, W.nonsing_inv_mul uW, G.nonsing_inv_mul uG,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcross, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.sub_re, Complex.smul_re,
    Complex.natCast_re, smul_eq_mul] at hr
  change 2 * b * K ≤ b ^ 2 * (trace (W⁻¹ * G)).re + (trace (G⁻¹ * W)).re
  linarith only [hr]

-- 配方所得线性项在有限维空间上连续，故其积分只依赖于对角元的均值。
private noncomputable def correction (A : Matrix (Fin N) (Fin K) ℂ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => (trace ((Aᴴ * A)⁻¹ * wgram A d)).re
      map_add' := by
        intro d e
        have he : wgram A (d + e) = wgram A d + wgram A e := by
          simp only [wgram, Pi.add_apply, Complex.ofReal_add, ← Matrix.diagonal_add,
            Matrix.mul_add, Matrix.add_mul]
        rw [he, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := by
        intro c d
        have he : wgram A (c • d) = c • wgram A d := by
          have hd : (fun i => ((c • d) i : ℂ)) = c • (fun i => (d i : ℂ)) := by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
          rw [wgram, hd, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, wgram]
        rw [he, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
        rfl }

private lemma lower_bound (hA : A.rank = K) (hb : 0 < b)
    (hv : v ∈ values A b (fun d => (wgram A d).PosDef)) : (K : ℝ) / b ≤ v := by
  obtain ⟨P, hP, hmean, hpd, ht, hv⟩ := hv
  have hi : Integrable (fun d => d) P := integrable_pi_iff.mpr (fun i => (hmean i).1)
  have hm : (∫ d, d ∂P) = fun _ => b := by
    funext i
    exact (eval_integral (f := fun d => d) (μ := P) (fun j => (hmean j).1) i).trans (hmean i).2
  have hc : (∫ d, correction A d ∂P) = b * K := by
    rw [(correction A).integral_comp_comm hi, hm]
    change (trace ((Aᴴ * A)⁻¹ * wgram A (fun _ => b))).re = _
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.PosDef.conjTranspose_mul_self A (gram_injective hA)).isUnit
    rw [gram_const, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hu,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    simp
  have hr : (∫ d, (tr A d).re ∂P) = v := by
    simpa only [Complex.reCLM_apply, hv, Complex.ofReal_re] using
      Complex.reCLM.integral_comp_comm ht
  have h1 : Integrable (fun d => b ^ 2 * (tr A d).re) P := ht.re.const_mul _
  have h2 : Integrable (fun d => correction A d) P := (correction A).integrable_comp hi
  have he : (∫ _d, 2 * b * (K : ℝ) ∂P) ≤
      ∫ d, b ^ 2 * (tr A d).re + correction A d ∂P :=
    integral_mono_ae (integrable_const _) (h1.add h2) (hpd.mono fun _ h => tangent hA b h)
  rw [integral_add h1 h2, integral_const_mul (b ^ 2), hr, hc, integral_const,
    probReal_univ, one_smul] at he
  apply (div_le_iff₀ hb).mpr
  apply le_of_mul_le_mul_left _ hb
  linarith only [he]

private lemma values_mono {f g : (Fin N → ℝ) → Prop} (hfg : ∀ d, f d → g d) :
    values A b f ⊆ values A b g := by
  rintro v ⟨P, hp, hm, hf, ht, hv⟩
  exact ⟨P, hp, hm, hf.mono hfg, ht, hv⟩

-- 若 x ≤ b < y，则赋予 x 的概率为 (y-b)/(y-x)，均值恰为 b。
private lemma two_point (hA : A.rank = K) (hb : 0 < b) {good : (Fin N → ℝ) → Prop}
    {x y : ℝ} (hx : x ≠ 0) (hxb : x ≤ b) (hy : b < y)
    (gx : good (fun _ => x)) (gy : good (fun _ => y))
    (hlink : x * (v * y - K) = K * (y - b)) : v ∈ values A b good := by
  have hy0 := hb.trans hy
  have hxy := sub_pos.mpr (hxb.trans_lt hy)
  let p : unitInterval := ⟨(y - b) / (y - x), div_nonneg (sub_nonneg.mpr hy.le) hxy.le,
    (div_le_one hxy).mpr (sub_le_sub_left hxb y)⟩
  have hm : (p : ℝ) * x + (1 - (p : ℝ)) * y = b := by
    change (y - b) / (y - x) * x + (1 - (y - b) / (y - x)) * y = b
    field_simp
    ring
  have hv : (p : ℝ) * (K / x) + (1 - (p : ℝ)) * (K / y) = v := by
    calc
      _ = (K : ℝ) * (x + y - b) / (x * y) := by
        field_simp
        linear_combination -(K : ℝ) * hm
      _ = v := by
        apply (div_eq_iff (mul_ne_zero hx hy0.ne')).mpr
        linear_combination -hlink
  refine ⟨bernoulliMeasure (fun _ : Fin N => x) (fun _ => y) p, inferInstance,
    fun i => ⟨integrable_bernoulliMeasure _ _ _ _, ?_⟩, ?_,
    integrable_bernoulliMeasure _ _ _ _, ?_⟩
  · rw [integral_bernoulliMeasure]
    exact hm
  · rw [bernoulliMeasure_def, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simpa using gx) _, Measure.ae_smul_measure (by simpa using gy) _⟩
  · rw [integral_bernoulliMeasure, (scalar_case hA hx).2, (scalar_case hA hy0.ne').2,
      Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, hv]

-- 取 y = 2b。目标在下界以上时，解出的 x 在 (0,b] 内。
private lemma attain_positive (hA : A.rank = K) (hk : 0 < (K : ℝ)) (hb : 0 < b)
    (hv : (K : ℝ) / b ≤ v) : v ∈ values A b (fun d => ∀ i, 0 < d i) := by
  have hvb := (div_le_iff₀ hb).mp hv
  have hy : b < 2 * b := by linarith
  have hd : 0 < v * (2 * b) - K := by linarith
  let x := (K : ℝ) * (2 * b - b) / (v * (2 * b) - K)
  have hx : 0 < x := div_pos (mul_pos hk (sub_pos.mpr hy)) hd
  have hxb : x ≤ b := by
    apply (div_le_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left hvb hb.le]
  exact two_point hA hb hx.ne' hxb hy (fun _ => hx) (fun _ => hb.trans hy)
    (div_mul_cancel₀ _ hd.ne')

-- 目标低于下界时，选 y > b 使 vy < K。此时 x 为负，两种取值仍都可逆。
private lemma attain_below (hA : A.rank = K) (hk : 0 < (K : ℝ)) (hb : 0 < b)
    (hv : v < (K : ℝ) / b) : v ∈ values A b (fun d => IsUnit (wgram A d)) := by
  obtain ⟨y, hy, hky⟩ : ∃ y : ℝ, b < y ∧ v * y < K := by
    by_cases h : 0 < v
    · have hbk : b < (K : ℝ) / v := (lt_div_iff₀ h).mpr (by
        rw [mul_comm]
        exact (lt_div_iff₀ hb).mp hv)
      obtain ⟨y, hy, hy'⟩ := exists_between hbk
      exact ⟨y, hy, by rw [mul_comm]; exact (lt_div_iff₀ h).mp hy'⟩
    · exact ⟨2 * b, by linarith, lt_of_le_of_lt
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by positivity)) hk⟩
  have hd := sub_neg.mpr hky
  let x := (K : ℝ) * (y - b) / (v * y - K)
  have hx : x < 0 := div_neg_of_pos_of_neg (mul_pos hk (sub_pos.mpr hy)) hd
  exact two_point hA hb hx.ne (hx.trans hb).le hy
    (scalar_case hA hx.ne).1 (scalar_case hA (hb.trans hy).ne').1 (div_mul_cancel₀ _ hd.ne)

end WeightedTrace

open WeightedTrace

theorem OMA.solution : type_of% @OMA.S_mo_131984_c2.main := by
  intro N K hK _ A hA b hb
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have h₁ : values A b (fun d => ∀ i, 0 < d i) ⊆
      values A b (fun d => (wgram A d).PosDef) :=
    values_mono fun _ hd => positive_gram hA hd
  have h₂ : values A b (fun d => (wgram A d).PosDef) ⊆ Set.Ici ((K : ℝ) / b) :=
    fun _ hv => lower_bound hA hb hv
  have h₃ : Set.Ici ((K : ℝ) / b) ⊆ values A b (fun d => ∀ i, 0 < d i) :=
    fun _ hv => attain_positive hA hk hb hv
  refine ⟨Set.Subset.antisymm (h₁.trans h₂) h₃, Set.Subset.antisymm h₂ (h₃.trans h₁),
    Set.eq_univ_of_forall fun v => ?_⟩
  rcases lt_or_ge v ((K : ℝ) / b) with hv | hv
  · exact attain_below hA hk hb hv
  · exact values_mono (fun d (hd : (wgram A d).PosDef) => hd.isUnit) (h₁ (h₃ hv))
