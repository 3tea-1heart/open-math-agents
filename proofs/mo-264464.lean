import OMAStatements.S_mo_264464

open MeasureTheory Set Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section
namespace TauMellin

private def prod (q : ℝ) : ℝ := ∏' n : ℕ, (1 - q ^ (n + 1))
private def nome (t : ℝ) : ℝ := Real.exp (-(2 * π * t))
private def d (t : ℝ) : ℝ := nome t * prod (nome t) ^ 24

private lemma prod_conv {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasProd (fun n : ℕ => 1 - q ^ (n + 1)) (prod q) := by
  have hs := ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)).neg
  simpa only [sub_eq_add_neg, prod] using (Real.multipliable_one_add_of_summable hs).hasProd

-- 有限乘积的损失至多是各因子损失的和。
private lemma prod_bounds {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1 / 100) :
    98 / 100 ≤ prod q ∧ prod q ≤ 1 := by
  have h1 : q < 1 := by linarith
  have hfin (s : Finset ℕ) :
      1 - ∑ n ∈ s, q ^ (n + 1) ≤ ∏ n ∈ s, (1 - q ^ (n + 1)) ∧
      ∏ n ∈ s, (1 - q ^ (n + 1)) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn, Finset.prod_insert hn]
      have h := mul_le_mul_of_nonneg_left ih.2 (pow_nonneg h0 (n+1))
      constructor
      · linarith [ih.1]
      · exact (mul_le_mul_of_nonneg_left ih.2
          (sub_nonneg.mpr (pow_le_one₀ h0 h1.le))).trans (by simp [pow_nonneg h0])
  have hp := prod_conv h0 h1
  refine ⟨ge_of_tendsto' hp (fun s => ?_), le_of_tendsto' hp (fun s => (hfin s).2)⟩
  refine le_trans ?_ (hfin s).1
  have hsum := (summable_geometric_of_lt_one h0 h1).sum_le_tsum s
    (fun i _ => pow_nonneg h0 i)
  rw [tsum_geometric_of_lt_one h0 h1] at hsum
  simp_rw [pow_succ, ← Finset.sum_mul]
  have hsmall : (1 - q)⁻¹ * q ≤ 2 / 100 := by
    rw [inv_mul_le_iff₀ (by linarith : 0 < 1 - q)]
    linarith
  linarith [mul_le_mul_of_nonneg_right hsum h0]

private lemma delta_eq {t : ℝ} (ht : 0 < t) :
    CuspForm.discriminant (ofComplex (I * t)) = (d t : ℂ) := by
  have hq : nome t < 1 := Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith [mul_pos this ht])
  have hp := (prod_conv (q := nome t) (Real.exp_pos _).le hq).map
    Complex.ofRealHom Complex.continuous_ofReal
  have hc : HasProd (fun n : ℕ => 1 - (nome t : ℂ) ^ (n + 1)) (prod (nome t) : ℂ) := by
    simpa [Function.comp_def] using hp
  have hz : (ofComplex (I * t) : ℂ) = I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa)]
  have hqz : Function.Periodic.qParam 1 (I * t) = (nome t : ℂ) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, nome,
      ofReal_exp, ofReal_neg, ofReal_mul, ofReal_ofNat]
    congr 1
    rw [← mul_assoc, mul_assoc _ I I, I_mul_I]
    ring
  rw [CuspForm.coe_discriminant, ModularForm.discriminant_eq_q_prod, hz]
  simp only [ModularForm.eta_q, hqz, hc.multipliable.tprod_pow, hc.tprod_eq,
    d, ofReal_mul, ofReal_pow]

private lemma d_pos {t : ℝ} (ht : 0 < t) : 0 < d t := by
  have hne : d t ≠ 0 := by
    intro he
    apply ModularForm.discriminant_ne_zero (ofComplex (I * t))
    rw [← CuspForm.coe_discriminant, delta_eq ht, he, ofReal_zero]
  exact lt_of_le_of_ne (mul_nonneg (Real.exp_pos _).le (Even.pow_nonneg (by decide : Even 24) _))
    hne.symm

private lemma d_inv {t : ℝ} (ht : 0 < t) : d t⁻¹ = t ^ 12 * d t := by
  have hz : (ofComplex (I * t) : ℂ) = I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa)]
  have hs : ModularGroup.S • ofComplex (I * t) = ofComplex (I * ↑t⁻¹) := by
    have hi : (ofComplex (I * ↑(t⁻¹)) : ℂ) = I * ↑(t⁻¹) := by
      rw [ofComplex_apply_of_im_pos (by simp [ht])]
    rw [modular_S_smul]
    ext1
    change (-(ofComplex (I * t) : ℂ))⁻¹ = _
    rw [hi, hz]
    simp [mul_comm]
  have h := congrFun ModularForm.discriminant_S_invariant (ofComplex (I * t))
  rw [ModularForm.SL_slash_apply, hs, ModularGroup.denom_S, hz, ← CuspForm.coe_discriminant,
    delta_eq (inv_pos.mpr ht), delta_eq ht] at h
  have hi : I ^ 12 = 1 := by rw [show 12 = 4 * 3 by decide, pow_mul, I_pow_four, one_pow]
  rw [zpow_neg, zpow_ofNat, mul_pow, hi, one_mul, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (ofReal_ne_zero.mpr ht.ne'))] at h
  apply Complex.ofReal_injective
  rw [ofReal_mul, ofReal_pow, mul_comm]
  exact h

private lemma nome_small {t : ℝ} (ht : 1 ≤ t) : nome t ≤ 1 / 375 := by
  have h : 375 ≤ Real.exp (2 * π * t) := by
    calc
      (375 : ℝ) ≤ (27 / 10 : ℝ) ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
  rw [nome, Real.exp_neg, one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h

private lemma d_bounds {t : ℝ} (ht : 1 ≤ t) : nome t / 2 ≤ d t ∧ d t ≤ nome t := by
  have h0 : 0 < nome t := Real.exp_pos _
  obtain ⟨hl, hu⟩ := prod_bounds h0.le (by linarith [nome_small ht])
  have hp : 1 / 2 ≤ prod (nome t) ^ 24 :=
    le_trans (by norm_num : (1:ℝ) / 2 ≤ (98 / 100 : ℝ) ^ 24)
      (pow_le_pow_left₀ (by norm_num) hl _)
  unfold d
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp h0.le]
  · exact mul_le_of_le_one_right h0.le (pow_le_one₀ (by linarith) hu)

-- 以 dt/t 积分时的实权函数，反演 t ↦ 1/t 对应 σ ↦ 12 - σ。
private def weight (σ t : ℝ) := t ^ σ * d t

private lemma weight_pos (σ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < weight σ t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (d_pos ht)

private lemma weight_inv (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    weight σ t⁻¹ = weight (12 - σ) t := by
  rw [weight, weight, d_inv ht, Real.inv_rpow ht.le, Real.rpow_sub ht, Real.rpow_ofNat]
  ring

private lemma weight_decay {σ t : ℝ} (hσ : σ ≤ 8) (ht : 1 ≤ t) :
    10 * weight σ (3 * t) ≤ weight σ t := by
  have h0 : 0 < nome t := Real.exp_pos _
  have hq : nome (3 * t) = nome t ^ 3 := by
    rw [nome, nome, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 := (d_bounds (show 1 ≤ 3 * t by linarith)).2
  rw [hq] at h3
  have hsmall : 10 * (3:ℝ)^8 * d (3 * t) ≤ d t := by
    have hs := pow_le_pow_left₀ h0.le (nome_small ht) 2
    linarith [mul_le_mul_of_nonneg_left hs h0.le, (d_bounds ht).1]
  have hpow : (3 : ℝ) ^ σ ≤ (3:ℝ) ^ 8 := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hσ
  have ht0 : 0 < t := by linarith
  rw [weight, weight, Real.mul_rpow (by norm_num) ht0.le]
  have h := mul_le_mul_of_nonneg_right hpow (d_pos (show 0 < 3 * t by positivity)).le
  calc
    _ = t ^ σ * (10 * (3:ℝ) ^ σ * d (3 * t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos ht0 _).le

private lemma middle_cos {t y : ℝ} (ht : 0 < t) (hl : t⁻¹ ≤ 3) (hu : t ≤ 3)
    (hy : |y| ≤ 1) : 1 / 3 ≤ Real.cos (Real.log t * y) := by
  have hlog : Real.log 3 ≤ 9 / 8 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (9:ℝ) / 8 = 1 + 1/8 by norm_num,
      Real.exp_add]
    exact le_trans (by norm_num : (3:ℝ) ≤ 27/10 * (1/8 + 1))
      (mul_le_mul (by linarith [Real.exp_one_gt_d9]) (Real.add_one_le_exp _)
        (by norm_num) (Real.exp_pos _).le)
  have hlt := (Real.log_le_log (inv_pos.mpr ht) hl).trans hlog
  rw [Real.log_inv] at hlt
  have hu' := (Real.log_le_log ht hu).trans hlog
  have hab : |Real.log t * y| ≤ 9 / 8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (by rw [mul_one, abs_le]; constructor <;> linarith)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := Real.log t * y)]

private lemma tail {σ t : ℝ} (hσ : σ ≤ 8) (ht : 3 ≤ t) :
    10 * weight σ t ≤ weight σ ((3:ℝ)⁻¹ * t) := by
  have h := weight_decay hσ (show 1 ≤ (3:ℝ)⁻¹ * t by linarith)
  rwa [mul_inv_cancel_left₀ (by norm_num : (3:ℝ) ≠ 0)] at h

-- 在中段利用余弦的正下界，在两端分别用一次伸缩来控制负部。
private lemma weight_estimate {s : ℂ} (hl : 4 ≤ s.re) (hu : s.re ≤ 8) (hy : |s.im| ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    7 * weight s.re t ≤ 21 * (weight s.re t * Real.cos (Real.log t * s.im)) +
      3 * (weight s.re (3 * t) + weight s.re ((3:ℝ)⁻¹ * t)) := by
  have hw := weight_pos s.re ht
  have hp := weight_pos s.re (show 0 < 3 * t by positivity)
  have hm := weight_pos s.re (show 0 < (3:ℝ)⁻¹ * t by positivity)
  have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.log t * s.im)) hw.le
  rcases le_total 3 t with h | h
  · linarith [tail hu h]
  rcases le_total 3 t⁻¹ with h' | h'
  · have ha := tail (show 12 - s.re ≤ 8 by linarith) h'
    rw [← mul_inv, weight_inv _ ht, weight_inv _ (show 0 < 3 * t by positivity),
      sub_sub_cancel] at ha
    linarith
  · linarith [mul_le_mul_of_nonneg_left (middle_cos ht h' h hy) hw.le]

private def kernel (σ t : ℝ) := weight σ t / t
private def wave (s : ℂ) (t : ℝ) := kernel s.re t * Real.cos (Real.log t * s.im)
private def integrand (s : ℂ) (t : ℝ) :=
  (t : ℂ) ^ (s - 1) * CuspForm.discriminant (ofComplex (I * t))

private lemma integrand_re (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (integrand s t).re = wave s t := by
  rw [integrand, delta_eq ht, cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),
    ← ofReal_log ht.le, mul_re, exp_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
    zero_mul, mul_zero, sub_zero, add_zero, ← Real.rpow_def_of_pos ht,
    Real.rpow_sub_one ht.ne', wave, kernel, weight]
  ring

private lemma wave_integral (s : ℂ) :
    IntegrableOn (wave s) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), wave s t) =
      (ModularForm.Λ (by norm_num : (0:ℤ) < 12) CuspForm.discriminant s).re := by
  have hm := (CuspForm.isStrongFEPair (by norm_num : (0:ℤ) < 12)
    CuspForm.discriminant).hasMellin s
  have hi : IntegrableOn (integrand s) (Ioi 0) := hm.1
  have he : (∫ t in Ioi (0:ℝ), integrand s t) =
      ModularForm.Λ (by norm_num : (0:ℤ) < 12) CuspForm.discriminant s := hm.2
  have hc : EqOn (fun t => (integrand s t).re) (wave s) (Ioi 0) :=
    fun _ ht => integrand_re s ht
  constructor
  · exact (integrableOn_congr_fun hc measurableSet_Ioi).mp hi.integrable.re
  · rw [← setIntegral_congr_fun measurableSet_Ioi hc, ← he]
    exact integral_re hi.integrable

private lemma kernel_integrable (σ : ℝ) : IntegrableOn (kernel σ) (Ioi 0) := by
  have he : wave (σ : ℂ) = kernel σ := by
    funext t
    simp [wave]
  rw [← he]
  exact (wave_integral _).1

private lemma kernel_integral_pos (σ : ℝ) : 0 < ∫ t in Ioi (0:ℝ), kernel σ t := by
  have hp (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < kernel σ t := div_pos (weight_pos σ ht) ht
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] kernel σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hp t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (kernel_integrable σ),
    Set.inter_eq_self_of_subset_right (show Ioi (0:ℝ) ⊆ Function.support (kernel σ) from
      fun t ht => (hp t ht).ne')]
  exact isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩

private def scaled (σ a t : ℝ) := weight σ (a * t) / t

private lemma scaled_integral (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (scaled σ a) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), scaled σ a t) = ∫ t in Ioi (0:ℝ), kernel σ t := by
  have he : scaled σ a = fun t => a * kernel σ (a * t) := by
    funext t
    rw [scaled, kernel, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']
  rw [he]
  constructor
  · have hi : IntegrableOn (fun t => kernel σ (a * t)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff _ _ ha, mul_zero]
      exact kernel_integrable σ
    exact hi.integrable.const_mul _
  · rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ ha, mul_zero, smul_eq_mul,
      mul_inv_cancel_left₀ ha.ne']

-- 两个缩放项分别与原核有相同的积分，故积分后仍有严格正的余量。
private lemma completed_pos {s : ℂ} (hl : 4 ≤ s.re) (hu : s.re ≤ 8) (hy : |s.im| ≤ 1) :
    0 < (ModularForm.Λ (by norm_num : (0:ℤ) < 12) CuspForm.discriminant s).re := by
  obtain ⟨hw, hwv⟩ := wave_integral s
  obtain ⟨hp, hpv⟩ := scaled_integral s.re (by norm_num : (0:ℝ) < 3)
  obtain ⟨hm, hmv⟩ := scaled_integral s.re (by norm_num : (0:ℝ) < 3⁻¹)
  have h1 := hw.integrable.const_mul 21
  have h2 := (hp.integrable.fun_add hm.integrable).const_mul 3
  have hbound :
      (∫ t in Ioi (0:ℝ), 7 * kernel s.re t) ≤
      ∫ t in Ioi (0:ℝ), 21 * wave s t +
        3 * (scaled s.re 3 t + scaled s.re 3⁻¹ t) := by
    refine setIntegral_mono_on ((kernel_integrable s.re).integrable.const_mul 7)
      (h1.fun_add h2) measurableSet_Ioi ?_
    intro t ht
    have hb := div_le_div_of_nonneg_right (weight_estimate hl hu hy (show 0 < t from ht))
      (show 0 ≤ t from le_of_lt ht)
    simp only [wave, kernel, scaled]
    convert hb using 1 <;> ring
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_add hp hm, hpv, hmv, hwv] at hbound
  linarith [kernel_integral_pos s.re]

end TauMellin
end

theorem OMA.solution : type_of% @OMA.S_mo_264464.main := by
  intro s hl hu hy
  have hp := TauMellin.completed_pos hl hu hy
  have hn : ModularForm.Λ (by norm_num : (0:ℤ) < 12) CuspForm.discriminant s ≠ 0 := by
    intro h
    rw [h, zero_re] at hp
    exact lt_irrefl _ hp
  have hg : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr
      (.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Gamma_ne_zero_of_re_pos (by linarith))
  exact mul_ne_zero hn (div_ne_zero two_ne_zero hg)
