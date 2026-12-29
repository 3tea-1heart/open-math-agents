import OMAReductions.R_mo_197894_R2

/-!
# Proof of `mo-197894.R2.H2`

Proves the shifted-mesh quadrature estimate for any Schwartz function `g : SchwartzMap ℝ ℝ`
and moment order `p : ℕ`:
  `(scale n)^6 * ((∑ k ∈ Finset.range (n+1), t_k^p * (g t_k / scale n)) - ∫ x, x^p * g x) → 0`
as `n → ∞`, where `scale n = n^(1/6)` and `t_k = (k - 2√n) / scale n`.

We form the complex-valued Schwartz function `φ(x) = ((x^p * g x : ℝ) : ℂ)` and split the
quadrature error into two pieces for `n ≥ 16`:
1. **Poisson summation error** between the full infinite shifted Riemann sum `∑' k : ℤ, φ t_k / s`
   and `∫ x, φ x`: applying `SchwartzMap.tsum_eq_tsum_fourier` to the rescaled Schwartz function
   `φ_s(u) = φ(u / s)` at shift `-2√n` expresses this error as
   `∑' m : ℤ, if m = 0 then 0 else 𝓕 φ (s * m) * fourier m (-2√n)`.
   Using the Schwartz decay of `𝓕 φ` of order `8`, this error is `O(s^(-8))`.
2. **Truncation tail** `∑' k : ℤ, if k ∈ {0, ..., n} then 0 else φ t_k / s`:
   for `n ≥ 16` and every integer `k ∉ {0, ..., n}`, `|t_k| ≥ s^2` and `|t_k| ≥ |k| / (2s)`,
   so Schwartz decay of `φ` of order `10` yields `|φ t_k| / s ≤ (4 D / s^15) / k^2`, giving a
   tail of `O(s^(-15))`.

Multiplying both bounds by `s^6 = n` gives `O(s^(-2)) + O(s^(-9)) → 0`.
-/

namespace OMA.P_mo_197894_R2_H2

open Filter MeasureTheory Real FourierTransform OMA.S_mo_197894
open scoped Topology SchwartzMap FourierTransform RealInnerProductSpace

private lemma scale_pow (n k : ℕ) : scale n ^ k = (n : ℝ) ^ (1 / 6 * k : ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]

private lemma scale_six (n : ℕ) : scale n ^ 6 = (n : ℝ) := by
  rw [scale_pow]
  norm_num

private lemma scale_three (n : ℕ) : scale n ^ 3 = Real.sqrt n := by
  rw [scale_pow, Real.sqrt_eq_rpow]
  norm_num

private lemma scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

private lemma tendsto_scale_atTop : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private noncomputable def scaleEquiv (s : ℝ) (hs : s ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (s⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (s • ContinuousLinearMap.id ℝ ℝ)
    (fun x => by simp [smul_eq_mul, mul_inv_cancel_left₀ hs])
    (fun x => by simp [smul_eq_mul, inv_mul_cancel_left₀ hs])

private lemma scaleEquiv_apply (s : ℝ) (hs : s ≠ 0) (u : ℝ) :
    scaleEquiv s hs u = u / s := by
  simp [scaleEquiv, div_eq_inv_mul]

private lemma fourier_rescaled (φ : 𝓢(ℝ, ℂ)) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv s hs.ne') φ) w =
      (s : ℂ) * 𝓕 φ (s * w) := by
  let φs : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv s hs.ne') φ
  change 𝓕 φs w = (s : ℂ) * 𝓕 φ (s * w)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hrew : (fun u : ℝ => 𝐞 (-⟪u, w⟫) • φs u) =
      fun u : ℝ => (fun y : ℝ => 𝐞 (-⟪y, s * w⟫) • φ y) (u / s) := by
    ext u
    have hinner : ⟪u, w⟫ = ⟪u / s, s * w⟫ := by
      change w * u = (s * w) * (u / s)
      field_simp [hs.ne']
    have hφs : φs u = φ (u / s) := by
      simp [φs, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleEquiv_apply]
    rw [hinner, hφs]
  rw [hrew, Measure.integral_comp_div (fun y : ℝ => 𝐞 (-⟪y, s * w⟫) • φ y) s,
    abs_of_pos hs, Complex.real_smul]

private lemma fourier_zero_eq_integral (φ : 𝓢(ℝ, ℂ)) :
    𝓕 φ 0 = ∫ y : ℝ, φ y := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp

private lemma norm_fourier_unitAddCircle (m : ℤ) (x : ℝ) :
    ‖fourier m (x : UnitAddCircle)‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma decay_bound_pow (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ k * ‖ψ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ψ.decay' k 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

private lemma tsum_fourier_tail_bound (φ : 𝓢(ℝ, ℂ)) {C : ℝ}
    (hC : ∀ ξ : ℝ, |ξ| ^ 8 * ‖𝓕 φ ξ‖ ≤ C) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ‖(∑' k : ℤ, φ ((a + (k : ℝ)) / s) / (s : ℂ)) - ∫ y : ℝ, φ y‖ ≤
      (C / s ^ 8) * ∑' m : ℤ, 1 / (m : ℝ) ^ 8 := by
  let φs : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv s hs.ne') φ
  have hpois := SchwartzMap.tsum_eq_tsum_fourier φs a
  have hterm_bound : ∀ m : ℤ,
      ‖if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)‖ ≤
        (C / s ^ 8) * (1 / (m : ℝ) ^ 8) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp
    · simp only [hm, ↓reduceIte, norm_mul, norm_fourier_unitAddCircle, mul_one]
      have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpos : 0 < s ^ 8 * (m : ℝ) ^ 8 := by
        have h1 : 0 < s ^ 8 := pow_pos hs 8
        have h2 : 0 < (m : ℝ) ^ 8 := by
          have hsq : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hm_ne
          have : (m : ℝ) ^ 8 = ((m : ℝ) ^ 2) ^ 4 := by ring
          rw [this]
          positivity
        exact mul_pos h1 h2
      have hdec := hC (s * (m : ℝ))
      have habs : |s * (m : ℝ)| ^ 8 = s ^ 8 * (m : ℝ) ^ 8 := by
        rw [abs_mul, mul_pow, abs_of_pos hs]
        have : |(m : ℝ)| ^ 8 = ((|(m : ℝ)| ^ 2) ^ 4) := by ring
        rw [this, sq_abs]
        ring
      rw [habs] at hdec
      have hle : ‖𝓕 φ (s * (m : ℝ))‖ ≤ C / (s ^ 8 * (m : ℝ) ^ 8) :=
        (le_div_iff₀' hpos).mpr hdec
      calc ‖𝓕 φ (s * (m : ℝ))‖ ≤ C / (s ^ 8 * (m : ℝ) ^ 8) := hle
        _ = (C / s ^ 8) * (1 / (m : ℝ) ^ 8) := by ring
  have hsum_p8 : Summable (fun m : ℤ => (1 : ℝ) / (m : ℝ) ^ 8) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hsum_maj : Summable (fun m : ℤ => (C / s ^ 8) * (1 / (m : ℝ) ^ 8)) :=
    hsum_p8.mul_left (C / s ^ 8)
  have hsum_tail_norm : Summable (fun m : ℤ =>
      ‖if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound hsum_maj
  have hsum_tail : Summable (fun m : ℤ =>
      if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) :=
    hsum_tail_norm.of_norm
  have hsum_rhs_div : Summable (fun m : ℤ => 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) := by
    have hfin : Summable (fun m : ℤ =>
        if m = 0 then 𝓕 φ (s * (0 : ℝ)) * fourier 0 (a : UnitAddCircle) else (0 : ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) (fun m hm => by
        simp only [Finset.mem_singleton] at hm
        simp [hm])
    have heq : (fun m : ℤ => 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) =
        fun m : ℤ => (if m = 0 then 𝓕 φ (s * (0 : ℝ)) * fourier 0 (a : UnitAddCircle) else 0) +
          (if m = 0 then 0 else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) := by
      ext m
      by_cases hm : m = 0 <;> simp [hm]
    rw [heq]
    exact hfin.add hsum_tail
  have hdiv_eq : (∑' k : ℤ, φ ((a + (k : ℝ)) / s) / (s : ℂ)) =
      (∫ y : ℝ, φ y) +
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle) := by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hlhs : (∑' k : ℤ, φ ((a + (k : ℝ)) / s) / (s : ℂ)) =
        (∑' k : ℤ, φs (a + (k : ℝ))) / (s : ℂ) := by
      rw [← tsum_div_const]
      congr 1
      ext k
      simp [φs, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, scaleEquiv_apply]
    rw [hlhs, hpois]
    have hrhs_scale : (∑' m : ℤ, 𝓕 φs m * fourier m (a : UnitAddCircle)) =
        (s : ℂ) * ∑' m : ℤ, 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle) := by
      rw [← tsum_mul_left]
      congr 1
      ext m
      rw [fourier_rescaled φ hs (m : ℝ), mul_assoc]
    rw [hrhs_scale, mul_div_cancel_left₀ _ hsC]
    have hsplit : (∑' m : ℤ, 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) =
        (∑' m : ℤ, if m = 0 then 𝓕 φ (s * (0 : ℝ)) * fourier 0 (a : UnitAddCircle) else (0 : ℂ)) +
        (∑' m : ℤ, if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)) := by
      have hfin : Summable (fun m : ℤ =>
          if m = 0 then 𝓕 φ (s * (0 : ℝ)) * fourier 0 (a : UnitAddCircle) else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := {0}) (fun m hm => by
          simp only [Finset.mem_singleton] at hm
          simp [hm])
      rw [← hfin.tsum_add hsum_tail]
      congr 1
      ext m
      by_cases hm : m = 0 <;> simp [hm]
    rw [hsplit]
    congr 1
    rw [tsum_ite_eq, mul_zero, fourier_zero, mul_one, fourier_zero_eq_integral]
  rw [hdiv_eq, add_sub_cancel_left]
  calc ‖∑' m : ℤ, if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)‖
      ≤ ∑' m : ℤ, ‖if m = 0 then (0 : ℂ) else 𝓕 φ (s * (m : ℝ)) * fourier m (a : UnitAddCircle)‖ :=
        norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' m : ℤ, (C / s ^ 8) * (1 / (m : ℝ) ^ 8) :=
        hsum_tail_norm.tsum_le_tsum hterm_bound hsum_maj
    _ = (C / s ^ 8) * ∑' m : ℤ, 1 / (m : ℝ) ^ 8 := tsum_mul_left

private lemma truncation_tail_bound (φ : 𝓢(ℝ, ℂ)) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x : ℝ, |x| ^ 10 * ‖φ x‖ ≤ D) {n : ℕ} (hn : 16 ≤ n) :
    ‖(∑ k ∈ Finset.range (n + 1),
        φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) -
      (∑' k : ℤ, φ (((-2 * Real.sqrt n) + (k : ℝ)) / scale n) / (scale n : ℂ))‖ ≤
      (4 * D / scale n ^ 15) * ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := by
  set s := scale n
  have hn_pos : 0 < n := by omega
  have hs : 0 < s := scale_pos hn_pos
  have hs3 : s ^ 3 = Real.sqrt n := scale_three n
  have hs6 : s ^ 6 = (n : ℝ) := scale_six n
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt n := by
    have : Real.sqrt 16 ≤ Real.sqrt n := Real.sqrt_le_sqrt hnR
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h2sqrt_le : 2 * Real.sqrt n ≤ (n : ℝ) / 2 := by
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  let F : ℤ → ℂ := fun k => φ (((-2 * Real.sqrt n) + (k : ℝ)) / s) / (s : ℂ)
  let S : Finset ℤ := (Finset.range (n + 1)).map ⟨Int.ofNat, Int.ofNat_injective⟩
  have hbound_k : ∀ k : ℤ,
      ‖if k ∈ S then (0 : ℂ) else F k‖ ≤ (4 * D / s ^ 15) * (1 / (k : ℝ) ^ 2) := by
    intro k
    by_cases hkS : k ∈ S
    · simp only [hkS, ↓reduceIte, norm_zero]
      positivity
    · simp only [hkS, ↓reduceIte]
      have hk_out : k < 0 ∨ (n : ℤ) < k := by
        by_contra h
        push Not at h
        apply hkS
        rw [Finset.mem_map]
        refine ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast]
        omega
      have hk_ne : (k : ℝ) ≠ 0 := by
        rcases hk_out with hlt | hgt
        · exact ne_of_lt (by exact_mod_cast hlt)
        · exact ne_of_gt (by exact_mod_cast (show (0 : ℤ) < k by omega))
      set t := ((-2 * Real.sqrt n) + (k : ℝ)) / s
      have ht_ge_s2 : s ^ 2 ≤ |t| := by
        rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
        rcases hk_out with hlt | hgt
        · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          have hneg : (-2 * Real.sqrt n) + (k : ℝ) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          have : s ^ 2 * s = s ^ 3 := by ring
          rw [this, hs3]
          linarith
        · have hkR : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (n : ℤ) ≤ k by omega)
          have hpos : 0 ≤ (-2 * Real.sqrt n) + (k : ℝ) := by linarith
          rw [abs_of_nonneg hpos]
          have : s ^ 2 * s = s ^ 3 := by ring
          rw [this, hs3]
          linarith
      have ht_ge_k : |(k : ℝ)| / (2 * s) ≤ |t| := by
        rw [abs_div, abs_of_pos hs, div_le_div_iff₀ (by positivity) hs]
        rcases hk_out with hlt | hgt
        · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          have hneg : (-2 * Real.sqrt n) + (k : ℝ) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg, abs_of_nonpos hkR]
          nlinarith
        · have hkR : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (n : ℤ) ≤ k by omega)
          have hpos : 0 ≤ (-2 * Real.sqrt n) + (k : ℝ) := by linarith
          have hk0 : 0 ≤ (k : ℝ) := by linarith
          rw [abs_of_nonneg hpos, abs_of_nonneg hk0]
          nlinarith
      have ht10 : s ^ 14 * (k : ℝ) ^ 2 / 4 ≤ |t| ^ 10 := by
        have h1 : (s ^ 2) ^ 8 ≤ |t| ^ 8 := pow_le_pow_left₀ (by positivity) ht_ge_s2 8
        have h2 : (|(k : ℝ)| / (2 * s)) ^ 2 ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_ge_k 2
        have hprod : (s ^ 2) ^ 8 * (|(k : ℝ)| / (2 * s)) ^ 2 ≤ |t| ^ 8 * |t| ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hlhs : (s ^ 2) ^ 8 * (|(k : ℝ)| / (2 * s)) ^ 2 = s ^ 14 * (k : ℝ) ^ 2 / 4 := by
          rw [div_pow, sq_abs]
          field_simp [hs.ne']
          ring
        have hrhs : |t| ^ 8 * |t| ^ 2 = |t| ^ 10 := by ring
        linarith
      have hdenom_pos : 0 < s ^ 14 * (k : ℝ) ^ 2 / 4 := by
        have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
        positivity
      have ht10_pos : 0 < |t| ^ 10 := lt_of_lt_of_le hdenom_pos ht10
      have hφ_le : ‖φ t‖ ≤ D / (s ^ 14 * (k : ℝ) ^ 2 / 4) := by
        have h1 : ‖φ t‖ ≤ D / |t| ^ 10 := (le_div_iff₀' ht10_pos).mpr (hD t)
        exact h1.trans (div_le_div_of_nonneg_left hD0 hdenom_pos ht10)
      change ‖φ t / (s : ℂ)‖ ≤ (4 * D / s ^ 15) * (1 / (k : ℝ) ^ 2)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      calc ‖φ t‖ / s ≤ (D / (s ^ 14 * (k : ℝ) ^ 2 / 4)) / s :=
            div_le_div_of_nonneg_right hφ_le hs.le
        _ = (4 * D / s ^ 15) * (1 / (k : ℝ) ^ 2) := by
            field_simp [hs.ne', hk_ne]
  have hsum_p2 : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hsum_maj : Summable (fun k : ℤ => (4 * D / s ^ 15) * (1 / (k : ℝ) ^ 2)) :=
    hsum_p2.mul_left (4 * D / s ^ 15)
  have hsum_out_norm : Summable (fun k : ℤ => ‖if k ∈ S then (0 : ℂ) else F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_k hsum_maj
  have hsum_out : Summable (fun k : ℤ => if k ∈ S then (0 : ℂ) else F k) :=
    hsum_out_norm.of_norm
  have hsum_in : Summable (fun k : ℤ => if k ∈ S then F k else (0 : ℂ)) :=
    summable_of_ne_finset_zero (s := S) (fun k hk => by simp [hk])
  have hF_split : (∑' k : ℤ, F k) =
      (∑ k ∈ Finset.range (n + 1), φ (((k : ℝ) - 2 * Real.sqrt n) / s) / (s : ℂ)) +
      (∑' k : ℤ, if k ∈ S then (0 : ℂ) else F k) := by
    have hadd : (∑' k : ℤ, F k) =
        (∑' k : ℤ, if k ∈ S then F k else (0 : ℂ)) +
        (∑' k : ℤ, if k ∈ S then (0 : ℂ) else F k) := by
      rw [← hsum_in.tsum_add hsum_out]
      congr 1
      ext k
      by_cases hk : k ∈ S <;> simp [hk]
    rw [hadd]
    congr 1
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [hk])]
    have hsumS : (∑ k ∈ S, if k ∈ S then F k else 0) = ∑ k ∈ S, F k :=
      Finset.sum_congr rfl (fun k hk => by simp [hk])
    rw [hsumS]
    simp only [S, Finset.sum_map, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, F]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hcomm : (-2 * Real.sqrt n) + ((k : ℤ) : ℝ) = (k : ℝ) - 2 * Real.sqrt n := by
      push_cast
      ring
    rw [hcomm]
  have hdiff : (∑ k ∈ Finset.range (n + 1),
        φ (((k : ℝ) - 2 * Real.sqrt n) / s) / (s : ℂ)) - (∑' k : ℤ, F k) =
      -(∑' k : ℤ, if k ∈ S then (0 : ℂ) else F k) := by
    rw [hF_split]
    ring
  rw [hdiff, norm_neg]
  calc ‖∑' k : ℤ, if k ∈ S then (0 : ℂ) else F k‖
      ≤ ∑' k : ℤ, ‖if k ∈ S then (0 : ℂ) else F k‖ := norm_tsum_le_tsum_norm hsum_out_norm
    _ ≤ ∑' k : ℤ, (4 * D / s ^ 15) * (1 / (k : ℝ) ^ 2) :=
        hsum_out_norm.tsum_le_tsum hbound_k hsum_maj
    _ = (4 * D / s ^ 15) * ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := tsum_mul_left

private lemma shifted_mesh_quadrature : OMA.R_mo_197894_R2.H2 := by
  intro g p
  have hpow : Function.HasTemperateGrowth (fun x : ℝ => x ^ p) :=
    Function.HasTemperateGrowth.id.pow p
  let φR : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x ^ p) g
  let φ : 𝓢(ℝ, ℂ) := φR.postcompCLM Complex.ofRealCLM
  have hφ_apply : ∀ x : ℝ, φ x = ((x ^ p * g x : ℝ) : ℂ) := by
    intro x
    simp [φ, φR, SchwartzMap.postcompCLM_apply, SchwartzMap.smulLeftCLM_apply_apply hpow]
  obtain ⟨D, hD0, hD⟩ := decay_bound_pow φ 10
  obtain ⟨C, _, hC⟩ := decay_bound_pow (𝓕 φ) 8
  set S8 : ℝ := ∑' m : ℤ, 1 / (m : ℝ) ^ 8
  set S2 : ℝ := ∑' k : ℤ, 1 / (k : ℝ) ^ 2
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖(scale n) ^ 6 * ((∑ k ∈ Finset.range (n + 1),
        let t := ((k : ℝ) - 2 * Real.sqrt n) / scale n
        t ^ p * (g t / scale n)) - ∫ x : ℝ, x ^ p * g x)‖ ≤
      (C * S8) / (scale n) ^ 2 + (4 * D * S2) / (scale n) ^ 9 := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hs : 0 < scale n := scale_pos (by omega)
    have hcast_sum : ((∑ k ∈ Finset.range (n + 1),
        (((k : ℝ) - 2 * Real.sqrt n) / scale n) ^ p *
          (g (((k : ℝ) - 2 * Real.sqrt n) / scale n) / scale n) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (n + 1),
          φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hφ_apply]
      push_cast
      ring
    have hcast_int : ((∫ x : ℝ, x ^ p * g x : ℝ) : ℂ) = ∫ x : ℝ, φ x := by
      simp_rw [hφ_apply]
      exact (integral_ofReal).symm
    have hnorm_eq : ‖(∑ k ∈ Finset.range (n + 1),
        (((k : ℝ) - 2 * Real.sqrt n) / scale n) ^ p *
          (g (((k : ℝ) - 2 * Real.sqrt n) / scale n) / scale n)) - ∫ x : ℝ, x ^ p * g x‖ =
        ‖(∑ k ∈ Finset.range (n + 1),
          φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) - ∫ x : ℝ, φ x‖ := by
      rw [← Complex.norm_real, Complex.ofReal_sub, hcast_sum, hcast_int]
    have h1 := truncation_tail_bound φ hD0 hD hn
    have h2 := tsum_fourier_tail_bound φ hC hs (-2 * Real.sqrt n)
    have htri : ‖(∑ k ∈ Finset.range (n + 1),
        φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) - ∫ x : ℝ, φ x‖ ≤
        (4 * D / scale n ^ 15) * S2 + (C / scale n ^ 8) * S8 := by
      calc ‖(∑ k ∈ Finset.range (n + 1),
            φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) - ∫ x : ℝ, φ x‖
          = ‖((∑ k ∈ Finset.range (n + 1),
              φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) -
              (∑' k : ℤ, φ (((-2 * Real.sqrt n) + (k : ℝ)) / scale n) / (scale n : ℂ))) +
            ((∑' k : ℤ, φ (((-2 * Real.sqrt n) + (k : ℝ)) / scale n) / (scale n : ℂ)) -
              ∫ x : ℝ, φ x)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hs 6)]
    dsimp only
    rw [hnorm_eq]
    calc scale n ^ 6 * ‖(∑ k ∈ Finset.range (n + 1),
            φ (((k : ℝ) - 2 * Real.sqrt n) / scale n) / (scale n : ℂ)) - ∫ x : ℝ, φ x‖
        ≤ scale n ^ 6 * ((4 * D / scale n ^ 15) * S2 + (C / scale n ^ 8) * S8) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (C * S8) / scale n ^ 2 + (4 * D * S2) / scale n ^ 9 := by
          field_simp [hs.ne']
          ring
  have htend_rhs : Tendsto (fun n : ℕ =>
      (C * S8) / (scale n) ^ 2 + (4 * D * S2) / (scale n) ^ 9) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (C * S8) / (scale n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_scale_atTop)
    have h9 : Tendsto (fun n : ℕ => (4 * D * S2) / (scale n) ^ 9) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 9 ≠ 0)).comp tendsto_scale_atTop)
    simpa using h2.add h9
  exact squeeze_zero_norm' hbound htend_rhs

end OMA.P_mo_197894_R2_H2

theorem OMA.solution : OMA.R_mo_197894_R2.H2 :=
  OMA.P_mo_197894_R2_H2.shifted_mesh_quadrature
