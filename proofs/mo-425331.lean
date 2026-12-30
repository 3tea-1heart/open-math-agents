import OMAStatements.S_mo_425331

open Real OMA.S_mo_425331

lemma diag_spread {H L θ ε₁ x y : ℝ} (hH : 0 < H) (hL : 0 < L) (hθ : 0 < θ) (hε₁ : 0 < ε₁)
    (hx0 : 0 ≤ x) (hHb : y ≤ H * x) (hLb : y ≤ x + L * x ^ (1 - θ)) :
    y - x ≤ ε₁ * x + max H (L * max 1 ((L / ε₁) ^ (1 / θ))) := by
  set M := max 1 ((L / ε₁) ^ (1 / θ))
  have hC1 : H ≤ max H (L * M) := le_max_left _ _
  have hC2 : L * M ≤ max H (L * M) := le_max_right _ _
  by_cases hx1 : x ≤ 1
  · linarith [mul_nonneg hε₁.le hx0, show y - x ≤ H by nlinarith]
  push Not at hx1
  have hxpos : 0 < x := by linarith
  by_cases hxM : x ≤ M
  · have hrp : x ^ (1 - θ) ≤ x := by simpa using rpow_le_rpow_of_exponent_le hx1.le (by linarith : 1 - θ ≤ 1)
    nlinarith [mul_nonneg hε₁.le hx0]
  push Not at hxM
  have hb : 0 < L / ε₁ := div_pos hL hε₁
  have hplt : L / ε₁ < x ^ θ := by
    have h2 := rpow_lt_rpow (rpow_nonneg hb.le _) ((le_max_right _ _).trans_lt hxM) hθ
    rwa [← rpow_mul hb.le, one_div_mul_cancel hθ.ne', rpow_one] at h2
  have hLl : L < ε₁ * x ^ θ := by linarith [(div_lt_iff₀ hε₁).mp hplt]
  have hmul : L * x ^ (1 - θ) < ε₁ * x := calc
    L * x ^ (1 - θ) < ε₁ * x ^ θ * x ^ (1 - θ) := mul_lt_mul_of_pos_right hLl (rpow_pos_of_pos hxpos _)
    _ = ε₁ * x ^ (θ + (1 - θ)) := by rw [mul_assoc, ← rpow_add hxpos]
    _ = ε₁ * x := by simp
  linarith [le_trans hH.le hC1]

lemma offdiag {K η ε₂ R b : ℝ} (hK : 0 < K) (hη : 0 < η) (hε₂ : 0 < ε₂) (hR : 0 ≤ R)
    (hp : b ^ (2 + η) ≤ K * R ^ 2) : b ≤ ε₂ * R + (K / ε₂ ^ 2) ^ (1 / η) := by
  set M := (K / ε₂ ^ 2) ^ (1 / η)
  have hM0 : 0 ≤ M := rpow_nonneg (div_nonneg hK.le (sq_nonneg _)) _
  by_cases h1 : b ≤ ε₂ * R
  · linarith
  by_cases h2 : b ≤ M
  · linarith [mul_nonneg hε₂.le hR]
  push Not at h1 h2
  have hbp : 0 < b := lt_of_le_of_lt (mul_nonneg hε₂.le hR) h1
  have hsq : ε₂ ^ 2 * R ^ 2 < b ^ 2 := by nlinarith [mul_nonneg hε₂.le hR]
  have hbp' : 0 < K / ε₂ ^ 2 := div_pos hK (sq_pos_of_pos hε₂)
  have hlt : K / ε₂ ^ 2 < b ^ η := by
    have := rpow_lt_rpow hM0 h2 hη
    rwa [← rpow_mul hbp'.le, one_div_mul_cancel hη.ne', rpow_one] at this
  have hprod : K * R ^ 2 < b ^ (2 + η) := by
    rw [rpow_add hbp, rpow_two]
    calc K * R ^ 2 = ε₂ ^ 2 * R ^ 2 * (K / ε₂ ^ 2) := by field_simp [hε₂.ne']
      _ ≤ b ^ 2 * (K / ε₂ ^ 2) := mul_le_mul_of_nonneg_right hsq.le hbp'.le
      _ < b ^ 2 * b ^ η := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hbp)
  linarith

lemma sq_spread {a : Fin 3 → ℝ} {m : ℝ} (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2)
    (hm0 : a 0 ≤ m) (hm2 : m ≤ a 2) : ∑ i : Fin 3, (a i - m) ^ 2 ≤ 3 * (a 2 - a 0) ^ 2 := by
  rw [Fin.sum_univ_three]
  nlinarith only [h01, h12, hm0, hm2]

theorem OMA.solution : type_of% @OMA.S_mo_425331.main := by
  intro G H δ J η K θ L hG hH hδ hJ hη hK hθ hL ε hε
  set ε₁ := ε / 4; set ε₂ := ε / 6
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  set C₁ := max H (L * max 1 ((L / ε₁) ^ (1 / θ)))
  set C₂ := (K / ε₂ ^ 2) ^ (1 / η)
  refine ⟨4 * C₁ + 3 * C₂, fun a b c ⟨ha0, ha01, ha12, hc0, hc01, hc12, hb01, hb12, _, htr,
    _, haH, hcH, _, hKineq, haL, hcL⟩ => ?_⟩
  set R := scalarCurv a c
  have hRA : R = 2 * (a 0 + a 1 + a 2) := by
    change (∑ i, a i) + (∑ i, c i) = _; rw [← htr, Fin.sum_univ_three]; ring
  have hRC : R = 2 * (c 0 + c 1 + c 2) := by
    change (∑ i, a i) + (∑ i, c i) = _; rw [htr, Fin.sum_univ_three]; ring
  have hR0 : 0 ≤ R := by linarith
  have ha0R : a 0 ≤ R / 6 := by linarith
  have ha2R : R / 6 ≤ a 2 := by linarith
  have hc0R : c 0 ≤ R / 6 := by linarith
  have hc2R : R / 6 ≤ c 2 := by linarith
  have hda := diag_spread hH hL hθ hε₁ ha0 haH haL
  have hdc := diag_spread hH hL hθ hε₁ hc0 hcH hcL
  have hb10 : 0 ≤ b 1 := (abs_nonneg (b 0)).trans hb01
  have hb20 : 0 ≤ b 2 := hb10.trans hb12
  have hb2p : (b 2) ^ (2 + η) ≤ K * R ^ 2 := by
    have h1 := rpow_le_rpow hb20 (by linarith only [hb10] : b 2 ≤ b 1 + b 2) (by linarith only [hη] : 0 ≤ 2 + η)
    have hac : a 0 * c 0 ≤ R ^ 2 := by nlinarith only [ha0, hc0, ha0R, hc0R, hR0]
    nlinarith only [h1, hKineq, hK, hac]
  have hdb := offdiag hK hη hε₂ hR0 hb2p
  have hfrob : ∑ i : Fin 3 ⊕ Fin 3, ∑ j : Fin 3 ⊕ Fin 3, (tracelessRm a b c i j) ^ 2 =
      (∑ i : Fin 3, (a i - R / 6) ^ 2) + (∑ i : Fin 3, (c i - R / 6) ^ 2) +
      2 * ∑ i : Fin 3, (b i) ^ 2 := by
    simp [tracelessRm, curvOp, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.diagonal, Matrix.one_apply, R]
    ring
  have hb_sq : ∑ i : Fin 3, (b i) ^ 2 ≤ 3 * (b 2) ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith only [hb01, hb12, hb10, abs_nonneg (b 0), sq_abs (b 0)]
  have hnorm : frobNorm (tracelessRm a b c) ≤ 2 * (a 2 - a 0) + 2 * (c 2 - c 0) + 3 * b 2 := by
    rw [frobNorm, hfrob]
    refine sqrt_le_iff.mpr ⟨by linarith only [ha01, ha12, hc01, hc12, hb20], ?_⟩
    nlinarith only [sq_spread ha01 ha12 ha0R ha2R, sq_spread hc01 hc12 hc0R hc2R, hb_sq,
      ha01, ha12, hc01, hc12, hb20]
  refine hnorm.trans ?_
  have h1 := mul_le_mul_of_nonneg_left ha0R hε₁.le
  have h2 := mul_le_mul_of_nonneg_left hc0R hε₁.le
  have he1 : ε₁ * (R / 6) = ε * R / 24 := by dsimp [ε₁]; ring
  have he2 : 3 * (ε₂ * R) = ε * R / 2 := by dsimp [ε₂]; ring
  linarith only [hda, hdc, hdb, h1, h2, he1, he2, mul_nonneg hε.le hR0]
