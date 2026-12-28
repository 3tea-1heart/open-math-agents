import OMAStatements.S_mo_165984

open UpperHalfPlane EisensteinSeries ModularForm
open scoped MatrixGroups Real Manifold ComplexConjugate Topology

noncomputable section

namespace OMA.S_mo_165984

private def κ : ℂ := 3 / (π : ℂ)
private def EStar (z : ℍ) : ℂ := E2 z - κ / z.im
private def coeff (z : ℍ) : ℂ := -κ * E2 z

private lemma k_ne : κ ≠ 0 := by
  unfold κ
  exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma im_ne (z : ℍ) : (z.im : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr z.im_ne_zero

-- 用实 Fréchet 导数提取虚部倒数的系数，全纯项在降算时消失。
private lemma lower_add {f : ℍ → ℂ} (hf : MDiff f) (b : ℂ) (z : ℍ) :
    lower (fun u ↦ f u + b / u.im) z = -b := by
  let Y := Complex.ofRealCLM.comp Complex.imCLM
  have hy : Y z ≠ 0 := im_ne z
  have hi := (hasDerivAt_inv hy).comp_hasFDerivAt (z : ℂ) (Y.hasFDerivAt)
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)
  have h := (hd.hasFDerivAt.restrictScalars ℝ).add (hi.const_mul b)
  have he : ((fun u : ℍ ↦ f u + b / u.im) ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      ((f ∘ ofComplex) + (fun u : ℂ ↦ b * (Y u)⁻¹)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
    simp [ofComplex_apply_of_im_pos hu, Y, div_eq_mul_inv]
  unfold lower
  rw [(h.congr_of_eventuallyEq he).fderiv]
  have hlin (D : ℂ →L[ℂ] ℂ) : D Complex.I = Complex.I * D 1 := by
    simpa using map_smul D Complex.I (1 : ℂ)
  simp [Y, hlin]
  field_simp [im_ne z]

-- 分母与其复共轭的差正好给出 E₂ 变换律中的附加项。
private lemma denom_conj (γ : SL(2, ℤ)) (z : ℍ) :
    conj (denom γ z) = denom γ z - 2 * Complex.I * γ 1 0 * z.im := by
  have hs := Complex.sub_conj (z : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, coe_im] at hs
  rw [ModularGroup.denom_apply]
  simp only [map_add, map_mul, map_intCast]
  linear_combination -(γ 1 0 : ℂ) * hs

private lemma star_transform (γ : SL(2, ℤ)) (z : ℍ) :
    EStar (γ • z) = denom γ z ^ 2 * EStar z := by
  have hd := denom_ne_zero γ z
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := congrFun (E2_slash_action γ) z
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2,
    riemannZeta_two, zpow_neg, zpow_ofNat] at h
  have hE : E2 (γ • z) = denom γ z ^ 2 * E2 z -
      2 * κ * Complex.I * γ 1 0 * denom γ z := by
    rw [← div_eq_mul_inv] at h
    rw [(div_eq_iff (pow_ne_zero 2 hd)).mp h]
    unfold κ
    field_simp
    ring
  unfold EStar
  rw [hE, ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, ← Complex.mul_conj,
    denom_conj, div_div_eq_mul_div]
  field_simp [im_ne z]
  ring

private lemma fix_i : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [modular_S_smul, UpperHalfPlane.ext_iff]
  norm_num

private lemma E2_i : E2 UpperHalfPlane.I = κ := by
  have h := star_transform ModularGroup.S UpperHalfPlane.I
  rw [fix_i, ModularGroup.denom_S, coe_I, Complex.I_sq] at h
  simp only [EStar, UpperHalfPlane.I_im, Complex.ofReal_one, div_one] at h
  linear_combination h / 2

private lemma factor (z w : ℍ) :
    completion coeff coeff (κ ^ 2) z w = EStar z * EStar w := by
  unfold completion coeff EStar
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma product_modular : Modular22 (completion coeff coeff (κ ^ 2)) := by
  intro γ δ z w
  rw [factor, factor, star_transform, star_transform]
  ring

-- 固定点切片上全纯函数与虚部倒数不可能相互抵消。
private lemma separate {a : ℍ → ℂ} (ha : MDiff a) (d : ℂ)
    (h : ∀ u : ℍ, κ * E2 u + a u + d / u.im = 0) :
    a = coeff ∧ d = 0 := by
  have hd : MDiff (fun u : ℍ ↦ κ * E2 u + a u) :=
    (mdifferentiable_const.mul E2_mdifferentiable).add ha
  have he := lower_add hd d UpperHalfPlane.I
  rw [funext h] at he
  have hz : d = 0 := by
    simpa [lower, Function.comp_def, eq_comm] using he
  refine ⟨funext fun u ↦ ?_, hz⟩
  have hu := h u
  rw [hz, zero_div, add_zero] at hu
  unfold coeff
  linear_combination hu

private lemma unique_coeff {a b : ℍ → ℂ} {c : ℂ}
    (ha : MDiff a) (hb : MDiff b) (h : Modular22 (completion a b c)) :
    a = coeff ∧ b = coeff ∧ c = κ ^ 2 := by
  have h₁ : ∀ w : ℍ, κ * E2 w + a w + (b UpperHalfPlane.I + c) / w.im = 0 := by
    intro w
    have e := h ModularGroup.S 1 UpperHalfPlane.I w
    rw [fix_i, one_smul, ModularGroup.denom_S, coe_I, Complex.I_sq,
      show denom (1 : SL(2, ℤ)) w = 1 by simp] at e
    simp only [completion, E2_i, UpperHalfPlane.I_im, Complex.ofReal_one, div_one,
      one_mul, one_pow, mul_one, add_div] at e ⊢
    linear_combination e / 2
  have h₂ : ∀ z : ℍ, κ * E2 z + b z + (a UpperHalfPlane.I + c) / z.im = 0 := by
    intro z
    have e := h 1 ModularGroup.S z UpperHalfPlane.I
    rw [fix_i, one_smul, ModularGroup.denom_S, coe_I, Complex.I_sq,
      show denom (1 : SL(2, ℤ)) z = 1 by simp] at e
    simp only [completion, E2_i, UpperHalfPlane.I_im, Complex.ofReal_one, div_one,
      one_mul, one_pow, mul_one, add_div] at e ⊢
    linear_combination e / 2
  obtain ⟨ha', _⟩ := separate ha _ h₁
  obtain ⟨hb', hc⟩ := separate hb _ h₂
  rw [ha', coeff, E2_i] at hc
  exact ⟨ha', hb', by linear_combination hc⟩

private lemma not_modular : ¬ Modular22 (fun z w ↦ E2 z * E2 w) := by
  intro h
  have h0 : Modular22 (completion (fun _ ↦ 0) (fun _ ↦ 0) 0) := by
    simpa [Modular22, completion] using h
  exact pow_ne_zero 2 k_ne
    (unique_coeff mdifferentiable_const mdifferentiable_const h0).2.2.symm

private lemma analytic_E2 (z : ℍ) : AnalyticAt ℂ (E2 ∘ ofComplex) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticOnNhd
    isOpen_upperHalfPlaneSet _ z.im_pos

private lemma analytic_star (z : ℍ) : AnalyticAt ℝ (EStar ∘ ofComplex) (z : ℂ) := by
  let Y := Complex.ofRealCLM.comp Complex.imCLM
  have hy : AnalyticAt ℝ (fun t : ℂ ↦ ((ofComplex t).im : ℂ)) (z : ℂ) := by
    apply (Y.analyticAt _).congr
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    rw [ofComplex_apply_of_im_pos ht]
    rfl
  have hn : ((ofComplex z).im : ℂ) ≠ 0 := im_ne _
  exact (analytic_E2 z).restrictScalars.sub (analyticAt_const.div hy hn)

private lemma bounded_star : IsBoundedAtImInfty EStar := by
  obtain ⟨M, y, h⟩ := isBoundedAtImInfty_iff.mp isBoundedAtImInfty_E2
  refine isBoundedAtImInfty_iff.mpr ⟨M + ‖κ‖, max y 1, fun z hz ↦ ?_⟩
  obtain ⟨hy, h1⟩ := max_le_iff.mp hz
  apply (norm_sub_le _ _).trans
  refine add_le_add (h z hy) ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
  exact div_le_self (norm_nonneg _) h1

-- 降算一个因子后，另一个因子保持不变。
private lemma lower_star_mul (d : ℂ) (z : ℍ) :
    lower (fun u ↦ EStar u * d) z = κ * d := by
  have hd : MDiff (fun u : ℍ ↦ E2 u * d) :=
    E2_mdifferentiable.mul mdifferentiable_const
  have he : (fun u ↦ EStar u * d) =
      (fun u : ℍ ↦ E2 u * d + -(κ * d) / u.im) := by
    funext u
    unfold EStar
    ring
  rw [he, lower_add hd, neg_neg]

private lemma harmonic_of_lower_const {f : ℍ → ℂ} {d : ℂ}
    (h : ∀ u, lower f u = d) (z : ℍ) : laplace2 f z = 0 := by
  simp [laplace2, funext h, Function.comp_def]

end OMA.S_mo_165984

open OMA.S_mo_165984

theorem OMA.solution : type_of% @OMA.S_mo_165984.main := by
  let F := completion coeff coeff (κ ^ 2)
  have hf : F = fun z w ↦ EStar z * EStar w := funext fun z ↦ funext (factor z)
  have hc : MDiff coeff := mdifferentiable_const.mul E2_mdifferentiable
  refine ⟨hc, product_modular, ?_, not_modular, ?_, ?_, ?_, pow_ne_zero 2 k_ne⟩
  · intro a b c ha hb
    refine ⟨unique_coeff ha hb, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    exact product_modular
  · intro z w
    let p := ((z : ℂ), (w : ℂ))
    constructor
    · exact ((analytic_E2 z).comp (f := Prod.fst) (x := p) analyticAt_fst).mul
        ((analytic_E2 w).comp (f := Prod.snd) (x := p) analyticAt_snd)
    · change AnalyticAt ℝ (fun p : ℂ × ℂ ↦ F (ofComplex p.1) (ofComplex p.2)) _
      rw [hf]
      exact ((analytic_star z).comp (f := Prod.fst) (x := p) analyticAt_fst).mul
        ((analytic_star w).comp (f := Prod.snd) (x := p) analyticAt_snd)
  · intro w
    change IsBoundedAtImInfty (fun z ↦ F z w) ∧ IsBoundedAtImInfty (F w)
    rw [hf]
    have h := Filter.const_boundedAtFilter atImInfty (EStar w)
    exact ⟨Filter.BoundedAtFilter.mul bounded_star h, Filter.BoundedAtFilter.mul h bounded_star⟩
  · intro z w
    change laplace2 (fun u ↦ F u w) z = 0 ∧ laplace2 (F z) w = 0 ∧
      lower (fun u ↦ F u w) z = κ * EStar w ∧ lower (F z) w = κ * EStar z ∧
      lower (fun v ↦ lower (fun u ↦ F u v) z) w = κ ^ 2
    rw [hf]
    have hright (v : ℍ) : lower (fun u ↦ EStar z * EStar u) v = κ * EStar z := by
      simp_rw [mul_comm (EStar z)]
      exact lower_star_mul _ _
    refine ⟨harmonic_of_lower_const (lower_star_mul (EStar w)) z,
      harmonic_of_lower_const hright w, lower_star_mul _ _, hright w, ?_⟩
    simp_rw [lower_star_mul, mul_comm κ, lower_star_mul, pow_two]

end
