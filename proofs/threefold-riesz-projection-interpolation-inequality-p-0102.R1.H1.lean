import OMAReductions.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1

-- Step threefold-riesz-projection-interpolation-inequality-p-0102.R1.H1: hypothesis H1 of reduction threefold-riesz-projection-interpolation-inequality-p-0102.R1
-- Credit: @benfavre

open OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102 MeasureTheory Set
open scoped BigOperators

section Helpers

private lemma continuous_poly (c : (Fin 3 → ℤ) →₀ ℂ) : Continuous (poly c) := by
  unfold poly
  refine continuous_finsetSum c.support fun k _ => ?_
  refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))

private lemma continuous_norm_poly_rpow (c : (Fin 3 → ℤ) →₀ ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun x : Fin 3 → ℝ => ‖poly c x‖ ^ r) :=
  (continuous_norm.comp (continuous_poly c)).rpow_const (fun _ => Or.inr (le_of_lt hr))

private lemma integrableOn_norm_poly_rpow (c : (Fin 3 → ℤ) →₀ ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : Fin 3 → ℝ => ‖poly c x‖ ^ r) (Set.Icc (0 : Fin 3 → ℝ) 1) :=
  (continuous_norm_poly_rpow c hr).continuousOn.integrableOn_compact isCompact_Icc

private lemma integral_norm_poly_rpow_nonneg (c : (Fin 3 → ℤ) →₀ ℂ) (r : ℝ) :
    0 ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖poly c x‖ ^ r :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) r

private lemma Lp_nonneg (c : (Fin 3 → ℤ) →₀ ℂ) (r : ℝ) : 0 ≤ Lp r (poly c) :=
  Real.rpow_nonneg (integral_norm_poly_rpow_nonneg c r) _

private lemma Lp_eq_zero_imp (c : (Fin 3 → ℤ) →₀ ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h0 : Lp r₁ (poly c) = 0) : Lp r₂ (poly c) = 0 := by
  set I : Set (Fin 3 → ℝ) := Set.Icc (0 : Fin 3 → ℝ) 1
  have hint_nn : 0 ≤ ∫ x in I, ‖poly c x‖ ^ r₁ := integral_norm_poly_rpow_nonneg c r₁
  have hint0 : ∫ x in I, ‖poly c x‖ ^ r₁ = 0 := by
    unfold OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.Lp at h0
    by_contra hne
    have hpos : 0 < ∫ x in I, ‖poly c x‖ ^ r₁ := lt_of_le_of_ne hint_nn (Ne.symm hne)
    have hrpos : 0 < (∫ x in I, ‖poly c x‖ ^ r₁) ^ (1 / r₁) := Real.rpow_pos_of_pos hpos _
    linarith
  have hae : (fun x : Fin 3 → ℝ => ‖poly c x‖ ^ r₁) =ᵐ[volume.restrict I] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) r₁)
      (integrableOn_norm_poly_rpow c hr₁)).mp hint0
  have hae2 : (fun x : Fin 3 → ℝ => ‖poly c x‖ ^ r₂) =ᵐ[volume.restrict I] 0 := by
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    have hnx : ‖poly c x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖poly c x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have := Real.rpow_pos_of_pos hpos r₁
      linarith
    rw [hnx, Real.zero_rpow (ne_of_gt hr₂)]
  unfold OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.Lp
  rw [integral_congr_ae hae2]
  simp only [Pi.zero_apply, integral_zero]
  exact Real.zero_rpow (by positivity)

end Helpers

theorem OMA.solution : OMA.R_threefold_riesz_projection_interpolation_inequality_p_0102_R1.H1 := by
  intro s p q w hs hp hq hw0 hw1 hrel c
  by_cases hw_zero : w = 0
  · subst hw_zero
    have hpq : p = q := by
      have h1 : 1 / p = 1 / q := by simpa using hrel
      exact inv_inj.mp (by simpa [one_div] using h1)
    subst hpq
    simp
  by_cases hw_one : w = 1
  · subst hw_one
    have hps : p = s := by
      have h1 : 1 / p = 1 / s := by simpa using hrel
      exact inv_inj.mp (by simpa [one_div] using h1)
    subst hps
    simp
  have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_zero)
  have h1w_pos : 0 < 1 - w := sub_pos.mpr (lt_of_le_of_ne hw1 hw_one)
  set I : Set (Fin 3 → ℝ) := Set.Icc (0 : Fin 3 → ℝ) 1
  set A : ℝ := Lp s (poly c)
  set B : ℝ := Lp q (poly c)
  have hA_nn : 0 ≤ A := Lp_nonneg c s
  have hB_nn : 0 ≤ B := Lp_nonneg c q
  by_cases hA0 : A = 0
  · rw [Lp_eq_zero_imp c hs hp hA0, hA0, Real.zero_rpow (ne_of_gt hw_pos), zero_mul]
  by_cases hB0 : B = 0
  · rw [Lp_eq_zero_imp c hq hp hB0, hB0, Real.zero_rpow (ne_of_gt h1w_pos), mul_zero]
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  let a : ℝ := s / (w * p)
  let b : ℝ := q / ((1 - w) * p)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab_inv : 1 / a + 1 / b = 1 := by
    dsimp [a, b]
    have hwp : w * p ≠ 0 := by positivity
    have h1wp : (1 - w) * p ≠ 0 := by positivity
    have hsne : s ≠ 0 := ne_of_gt hs
    have hqne : q ≠ 0 := ne_of_gt hq
    have hpne : p ≠ 0 := ne_of_gt hp
    calc 1 / (s / (w * p)) + 1 / (q / ((1 - w) * p))
        = p * (w / s + (1 - w) / q) := by field_simp
      _ = p * (1 / p) := by rw [← hrel]
      _ = 1 := by field_simp
  have ha1 : 1 < a := by
    have hinv_lt : 1 / a < 1 := by
      have : 0 < 1 / b := by positivity
      linarith
    rwa [div_lt_one ha_pos] at hinv_lt
  have hconj : a.HolderConjugate b := Real.holderConjugate_iff.mpr ⟨ha1, by simpa [one_div] using hab_inv⟩
  have hAs : ∫ x in I, ‖poly c x‖ ^ s = A ^ s := by
    dsimp only [A]
    unfold OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.Lp
    rw [← Real.rpow_mul (integral_norm_poly_rpow_nonneg c s)]
    have hmul : 1 / s * s = 1 := one_div_mul_cancel (ne_of_gt hs)
    rw [hmul, Real.rpow_one]
  have hBq : ∫ x in I, ‖poly c x‖ ^ q = B ^ q := by
    dsimp only [B]
    unfold OMA.S_threefold_riesz_projection_interpolation_inequality_p_0102.Lp
    rw [← Real.rpow_mul (integral_norm_poly_rpow_nonneg c q)]
    have hmul : 1 / q * q = 1 := one_div_mul_cancel (ne_of_gt hq)
    rw [hmul, Real.rpow_one]
  let lhs_fn : (Fin 3 → ℝ) → ℝ := fun x => ‖poly c x‖ ^ p / (A ^ (w * p) * B ^ ((1 - w) * p))
  let rhs_fn : (Fin 3 → ℝ) → ℝ := fun x =>
    (‖poly c x‖ ^ s / A ^ s) / a + (‖poly c x‖ ^ q / B ^ q) / b
  have hpt : ∀ x : Fin 3 → ℝ, lhs_fn x ≤ rhs_fn x := by
    intro x
    let u : ℝ := ‖poly c x‖ ^ (w * p) / A ^ (w * p)
    let v : ℝ := ‖poly c x‖ ^ ((1 - w) * p) / B ^ ((1 - w) * p)
    have hu_nn : 0 ≤ u := by positivity
    have hv_nn : 0 ≤ v := by positivity
    have hyoung := Real.young_inequality_of_nonneg hu_nn hv_nn hconj
    have huv : u * v = lhs_fn x := by
      dsimp [u, v, lhs_fn]
      rw [div_mul_div_comm]
      congr 1
      by_cases hnx : ‖poly c x‖ = 0
      · rw [hnx, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
          Real.zero_rpow (ne_of_gt hp), mul_zero]
      · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnx))]
        congr 1
        ring
    have hua : u ^ a = ‖poly c x‖ ^ s / A ^ s := by
      dsimp [u]
      rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hA_nn]
      have hm : w * p * a = s := by
        dsimp [a]
        field_simp
      rw [hm]
    have hvb : v ^ b = ‖poly c x‖ ^ q / B ^ q := by
      dsimp [v]
      rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hB_nn]
      have hm : (1 - w) * p * b = q := by
        dsimp [b]
        field_simp
      rw [hm]
    dsimp only [rhs_fn]
    rw [← huv, ← hua, ← hvb]
    exact hyoung
  have hint_lhs : IntegrableOn lhs_fn I :=
    (integrableOn_norm_poly_rpow c hp).div_const _
  have hint_rhs : IntegrableOn rhs_fn I :=
    (((integrableOn_norm_poly_rpow c hs).div_const _).div_const _).add
      (((integrableOn_norm_poly_rpow c hq).div_const _).div_const _)
  have hmono : ∫ x in I, lhs_fn x ≤ ∫ x in I, rhs_fn x :=
    integral_mono hint_lhs hint_rhs hpt
  have hI_lhs : ∫ x in I, lhs_fn x = (∫ x in I, ‖poly c x‖ ^ p) / (A ^ (w * p) * B ^ ((1 - w) * p)) :=
    integral_div _ _
  have hI_rhs : ∫ x in I, rhs_fn x = 1 := by
    dsimp [rhs_fn]
    rw [integral_add
      (((integrableOn_norm_poly_rpow c hs).div_const _).div_const _)
      (((integrableOn_norm_poly_rpow c hq).div_const _).div_const _),
      integral_div, integral_div, integral_div, integral_div, hAs, hBq,
      div_self (ne_of_gt (Real.rpow_pos_of_pos hA_pos s)),
      div_self (ne_of_gt (Real.rpow_pos_of_pos hB_pos q))]
    exact hab_inv
  rw [hI_lhs, hI_rhs] at hmono
  have hden_pos : 0 < A ^ (w * p) * B ^ ((1 - w) * p) := by positivity
  have hInt_le : ∫ x in I, ‖poly c x‖ ^ p ≤ A ^ (w * p) * B ^ ((1 - w) * p) := by
    rwa [div_le_one hden_pos] at hmono
  have hpow := Real.rpow_le_rpow (integral_norm_poly_rpow_nonneg c p) hInt_le (by positivity : 0 ≤ 1 / p)
  have hrhs_eq : (A ^ (w * p) * B ^ ((1 - w) * p)) ^ (1 / p) = A ^ w * B ^ (1 - w) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn]
    have h1 : w * p * (1 / p) = w := by field_simp
    have h2 : (1 - w) * p * (1 / p) = 1 - w := by field_simp
    rw [h1, h2]
  rw [hrhs_eq] at hpow
  exact hpow
