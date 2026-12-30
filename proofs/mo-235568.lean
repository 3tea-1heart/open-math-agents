import OMAStatements.S_mo_235568
import Mathlib

namespace Aux235568
open Complex ComplexConjugate
open OMA.S_mo_235568


/-- real-linear map w ↦ A w + B conj w -/
noncomputable def W (A B : ℂ) : ℂ →L[ℝ] ℂ := A • (ContinuousLinearMap.id ℝ ℂ) + B • (conjCLE : ℂ →L[ℝ] ℂ)

theorem W_apply (A B w : ℂ) : W A B w = A * w + B * conj w := rfl

theorem dz_of {f : ℂ → ℂ} {A B z : ℂ} (h : HasFDerivAt f (W A B) z) : dz f z = A := by
  rw [dz, h.fderiv, W_apply, W_apply, conj_I, map_one]
  linear_combination (-(A - B) / 2) * I_mul_I

theorem dzbar_of {f : ℂ → ℂ} {A B z : ℂ} (h : HasFDerivAt f (W A B) z) : dzbar f z = B := by
  rw [dzbar, h.fderiv, W_apply, W_apply, conj_I, map_one]
  linear_combination ((A - B) / 2) * I_mul_I

theorem hW_sum {n : ℕ} (p : Fin n → ℂ) (a : Fin n → ℂ) (z : ℂ) (hz : z ∈ U p) :
    HasFDerivAt (fun w : ℂ => ∑ i, a i * (Real.log (‖w - p i‖ ^ 2) : ℂ))
      (W (∑ i, a i / (z - p i)) (∑ i, a i / conj (z - p i))) z := by
  refine (HasFDerivAt.fun_sum fun i _ => (ofRealCLM.hasFDerivAt.comp z ((((hasFDerivAt_id z).sub_const (p i)).norm_sq).log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hz i)))))).const_mul (a i)).congr_fderiv ?_
  ext1 w
  simp only [sum_apply, W_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : z - p i ≠ 0 := sub_ne_zero.2 (hz i)
  have h5 : conj (z - p i) ≠ 0 := (map_ne_zero _).2 h0
  simp [Complex.inner, ← normSq_eq_norm_sq, - mul_re, - map_sub]
  rw [re_eq_add_conj, normSq_eq_conj_mul_self, map_mul, conj_conj]
  field_simp

theorem dz_φ {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (z : ℂ) (hz : z ∈ U p) :
    dz (fun w => (φ p α w : ℂ)) z = g p (fun i => α i) z := by
  simp only [φ, ofReal_sum, ofReal_mul]
  exact dz_of (hW_sum p _ z hz)

theorem dzbar_g {n : ℕ} (p b : Fin n → ℂ) (z : ℂ) (hz : z ∈ U p) : dzbar (g p b) z = 0 := by
  have : DifferentiableAt ℂ (g p b) z := DifferentiableAt.fun_sum fun i _ =>
    (differentiableAt_const _).div (differentiableAt_id.sub_const _) (sub_ne_zero.2 (hz i))
  simp [dzbar, this.fderiv_restrictScalars ℝ, fderiv_eq_smul_deriv, ← mul_assoc]

theorem smooth_log (p z : ℂ) (h : z ≠ p) : ContDiffAt ℝ ⊤ (fun w : ℂ => Real.log (‖w - p‖ ^ 2)) z :=
  ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))

theorem part1a {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) : IsHarmonic (U p) (φ p α) (g p b) := by
  intro z hz
  refine ⟨ContDiffAt.sum fun i _ => contDiffAt_const.mul (smooth_log _ _ (hz i)),
    ContDiffAt.sum fun i _ => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 (hz i))), dzbar_g p b z hz, ?_⟩
  have h1 : (dz fun w => (φ p α w : ℂ)) =ᶠ[nhds z] g p fun i => α i :=
    (Filter.eventually_all.2 fun i => isOpen_ne.mem_nhds (hz i)).mono (dz_φ p α)
  rw [dzbar, h1.fderiv_eq]
  exact dzbar_g p _ z hz

/-- the frame -/
noncomputable def vv {n : ℕ} (p : Fin n → ℂ) (b : Fin n → ℂ) (l : ℂ) (z : ℂ) : ℂ :=
  exp (∑ i, (-l * conj (b i)) * (Real.log (‖z - p i‖ ^ 2) : ℂ))

theorem hW_v {n : ℕ} (p : Fin n → ℂ) (b : Fin n → ℂ) (l z : ℂ) (hz : z ∈ U p) :
    HasFDerivAt (vv p b l) (W (vv p b l z * ∑ i, (-l * conj (b i)) / (z - p i))
      (vv p b l z * ∑ i, (-l * conj (b i)) / conj (z - p i))) z := by
  refine (hW_sum p _ z hz).cexp.congr_fderiv ?_
  ext1 w
  simp [W_apply, vv]
  ring

theorem part1b {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) (l : ℂ) :
    IsFrame (U p) (φ p α) (g p b) l (vv p b l) (fun z => ∑ i, res (α i) (b i) l / (z - p i)) := by
  intro z hz
  refine ⟨exp_ne_zero _, (ContDiffAt.sum fun i _ => contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp z (smooth_log _ _ (hz i)))).cexp, ?_, ?_⟩
  · rw [dzbar_of (hW_v p b l z hz), g, map_sum]
    simp only [neg_mul, neg_div, Finset.sum_neg_distrib, map_div₀, mul_div_assoc, ← Finset.mul_sum]
    ring
  · have : ∑ i, res (α i) (b i) l / (z - p i) = l * ∑ i, (-l * conj (b i)) / (z - p i) + l * g p (fun i => α i) z + g p b z := by
      simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib, res]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [dz_of (hW_v p b l z hz), dz_φ p α z hz]
    simp only [this]
    ring

theorem part1c {n : ℕ} (p : Fin n → ℂ) (α : Fin n → ℝ) (b : Fin n → ℂ) (l z : ℂ) (hz : z ∈ U p) :
    ‖vv p b l z‖ * Real.exp (φ p α z / 2) = ∏ i, ‖z - p i‖ ^ wt (α i) (b i) l := by
  rw [vv, norm_exp, ← Real.exp_add, re_sum, φ, Finset.sum_div, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz i))), re_mul_ofReal, Real.log_pow, wt]
  congr 1
  simp
  ring

theorem part2 (l : ℂ) : Function.Bijective fun x : ℝ × ℂ => (wt x.1 x.2 l, res x.1 x.2 l) := by
  have key : ∀ (α : ℝ) (b : ℂ), res α b l = b * (1 + (normSq l : ℝ)) + l * (wt α b l : ℝ) := by
    intro α b
    rw [res, wt]
    push_cast [re_eq_add_conj, normSq_eq_conj_mul_self, map_mul, conj_conj]
    ring
  have hpos : ((1 : ℂ) + (normSq l : ℝ)) ≠ 0 := mod_cast (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg l)).ne'
  constructor
  · rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [key, key, h1] at h2
    obtain rfl := mul_right_cancel₀ hpos (add_right_cancel h2)
    simpa [wt] using h1
  · rintro ⟨w, r⟩
    let b := (r - l * w) / (1 + (normSq l : ℝ))
    have hw : wt (w + 2 * (l * conj b).re) b l = w := add_sub_cancel_right _ _
    refine ⟨(w + 2 * (l * conj b).re, b), Prod.ext hw ?_⟩
    change res _ _ _ = r
    rw [key, hw, div_mul_cancel₀ _ hpos]
    ring

theorem part3 (l : ℂ) (hl : l ≠ 0) : ¬ Function.Injective fun x : ℝ × ℂ => res x.1 x.2 l := fun h =>
  hl (congrArg Prod.snd (h (a₁ := (normSq l - 1, l)) (a₂ := 0) (by simp [res, normSq_eq_conj_mul_self]; ring)))

theorem part4 (P : Polynomial ℂ) :
    (P.natDegree ≤ 2 ∧ ∀ l : ℂ, l ≠ 0 → P.eval l = -l ^ 2 * conj (P.eval (-1 / conj l))) ↔
      ∃ (α : ℝ) (b : ℂ), ∀ l, P.eval l = res α b l := by
  constructor
  · rintro ⟨hd, h⟩
    have hP : ∀ l, P.eval l = P.coeff 0 + P.coeff 1 * l + P.coeff 2 * l ^ 2 := fun l => by
      simp [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ]
    have h1 := h 1 one_ne_zero
    have h2 := h (-1) (by norm_num)
    have h3 := h 2 two_ne_zero
    norm_num [hP, map_ofNat] at h1 h2 h3
    have e1 : conj (P.coeff 1) = P.coeff 1 := by linear_combination (h2 - h1) / 2
    have e2 : P.coeff 2 = -conj (P.coeff 0) := by linear_combination h3 / 3 - (h1 + h2) / 6 + 2 / 3 * e1
    obtain ⟨r, hr⟩ := conj_eq_iff_real.1 e1
    refine ⟨r, P.coeff 0, fun l => ?_⟩
    rw [hP, res, e2, hr]
    ring
  · rintro ⟨α, b, h⟩
    have hP : P = Polynomial.C b + Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C (-conj b) * Polynomial.X ^ 2 :=
      Polynomial.funext fun l => by
        simp [h, res]
        ring
    refine ⟨by rw [hP]; compute_degree, fun l hl => ?_⟩
    simp [h, res]
    field_simp
    ring

section transport
variable {n : ℕ} (p : Fin n → ℂ) (γ : ℝ → ℂ)

/-- logarithmic integral along the curve -/
noncomputable def J (i : Fin n) (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, deriv γ s / (γ s - p i)

theorem J_deriv (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (i : Fin n) (t : ℝ) : HasDerivAt (J p γ i) (deriv γ t / (γ t - p i)) t :=
  (((hγ.continuous_deriv le_rfl).div (hγ.continuous.sub continuous_const) fun s => sub_ne_zero.2 (hU s i)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem const_of {F : ℝ → ℂ} (h : ∀ t, HasDerivAt F 0 t) : F 1 = F 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0

theorem part5 (hγ : ContDiff ℝ 1 γ) (hU : ∀ t, γ t ∈ U p) (h01 : γ 0 = γ 1) :
    ∃ w : Fin n → ℤ, (∀ i, ∫ t in (0 : ℝ)..1, deriv γ t / (γ t - p i) = 2 * Real.pi * I * w i) ∧
      ∀ (α : Fin n → ℝ) (b : Fin n → ℂ) (f : ℝ → ℂ), IsParallel (φ p α) (g p b) γ f → f 1 = (∏ i, mon (α i) (b i) ^ w i) * f 0 := by
  have winding i : ∃ w : ℤ, J p γ i 1 = 2 * Real.pi * I * w := by
    have h1 t : HasDerivAt (fun t => exp (-J p γ i t) * (γ t - p i)) 0 t := by
      refine ((J_deriv p γ hγ hU i t).neg.cexp.mul ((hγ.differentiable one_ne_zero t).hasDerivAt.sub_const (p i))).congr_deriv ?_
      have := sub_ne_zero.2 (hU t i)
      field_simp
      ring
    have h4 : exp (-J p γ i 1) = 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 (hU 1 i)) (by simpa [J, h01] using const_of h1)
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h4
    exact ⟨-m, by push_cast; linear_combination -hm⟩
  choose w hw using winding
  refine ⟨w, hw, fun α b f hf => ?_⟩
  let S : ℝ → ℂ := fun t => ∑ i, ((α i + b i) * J p γ i t + conj (b i * J p γ i t))
  have h1 t : HasDerivAt (fun t => exp (S t) * f t) 0 t := by
    have hS : HasDerivAt S ((dz (fun w => (φ p α w : ℂ)) (γ t) + g p b (γ t)) * deriv γ t + conj (g p b (γ t) * deriv γ t)) t := by
      refine (HasDerivAt.fun_sum fun i _ => ((J_deriv p γ hγ hU i t).const_mul _).add ((J_deriv p γ hγ hU i t).const_mul (b i)).star).congr_deriv ?_
      rw [dz_φ p α _ (hU t), g, g, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    exact (hS.cexp.mul (hf t)).congr_deriv (by ring)
  have h2 := const_of h1
  rw [show S 0 = 0 by simp [S, J], exp_zero, one_mul] at h2
  have h3 : exp (-S 1) = ∏ i, mon (α i) (b i) ^ w i := by
    simp only [S, ← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mon, ← exp_int_mul]
    congr 1
    have h1 := sub_conj (b i)
    simp only [map_mul, conj_I, conj_ofReal, map_ofNat, map_intCast, hw]
    push_cast at h1
    linear_combination (-2 * Real.pi * I * w i) * h1 - 4 * Real.pi * w i * (b i).im * I_mul_I
  rw [← h3, ← h2, exp_neg, inv_mul_cancel_left₀ (exp_ne_zero _)]
end transport

theorem beta (α : ℝ) (b : ℂ) : wt α b 1 - (res α b 1).re = -2 * b.re := by
  simp [wt, res]

theorem part6 (α α' : ℝ) (b b' : ℂ) : (mon α b = mon α' b' ∧ wt α b 1 - (res α b 1).re = wt α' b' 1 - (res α' b' 1).re) ↔
      (b = b' ∧ ∃ m : ℤ, α' = α + m) := by
  rw [beta, beta, mon, mon, exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨⟨m, hm⟩, h2⟩
    have h3 := congrArg re hm
    have h4 := congrArg im hm
    simp at h3 h4
    exact ⟨Complex.ext (by linarith) (by simpa [Real.pi_ne_zero] using h3), m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination h4)⟩
  · rintro ⟨rfl, m, rfl⟩
    exact ⟨⟨m, by push_cast; ring⟩, rfl⟩

theorem part7 (c : ℂ) (β : ℝ) (hc : c ≠ 0) : ∃ (α : ℝ) (b : ℂ), mon α b = c ∧ wt α b 1 - (res α b 1).re = β := by
  refine ⟨-(log c).im / (2 * Real.pi), ⟨-β / 2, (log c).re / (4 * Real.pi)⟩, ?_, ?_⟩
  · refine (congrArg exp ?_).trans (exp_log hc)
    conv_rhs => rw [← re_add_im (log c)]
    push_cast
    field_simp
    ring
  · rw [beta]
    ring

end Aux235568

open Aux235568 in
theorem OMA.solution : type_of% @OMA.S_mo_235568.main := by
  exact ⟨fun n p α b => ⟨part1a p α b, fun l => ⟨vv p b l, part1b p α b l, part1c p α b l⟩⟩, part2, part3, part4, fun _ => part5,
    part6, part7, fun x => by simp [OMA.S_mo_235568.mon]⟩
