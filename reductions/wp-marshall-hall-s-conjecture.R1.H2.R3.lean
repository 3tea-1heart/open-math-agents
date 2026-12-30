import OMAReductions.R_wp_marshall_hall_s_conjecture_R1

/-!
# Sign, Small-Exponent, and Parity Reduction for Marshall Hall's Conjecture (`R1.H2`)

Unconditionally discharges:
- `1/2 ≤ ε` (for all `x, y ∈ ℤ` with `y² ≠ x³`, `1 ≤ |y² - x³|`, whereas `|x|^(1/2 - ε) ≤ 1`,
  so `c = 1/2` suffices unconditionally);
- `x ≤ 0` (for `x = 0`, `|0|^(1/2 - ε) ≤ 1 ≤ |y²|`; for `x ≤ -1`, `|y² - x³| ≥ |x|³ ≥ |x| ≥ |x|^(1/2 - ε)`);
- `y = 0` (`|0 - x³| = x³ ≥ x ≥ x^(1/2 - ε)`) and `y < 0` (via `(-y)² = y²`).

Normalizes `wp-marshall-hall-s-conjecture.R1.H2` to `0 < ε < 1/2`, `0 < x` (non-square), `0 < y`,
and splits into `Even x` (`H1`) and `Odd x` (`H2`).
-/

namespace OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R3

private lemma one_le_abs_diff {x y : ℤ} (hne : y ^ 2 ≠ x ^ 3) :
    (1 : ℝ) ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  have hInt : (1 : ℤ) ≤ |y ^ 2 - x ^ 3| := by
    have hnz : y ^ 2 - x ^ 3 ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < |y ^ 2 - x ^ 3| := abs_pos.mpr hnz
    omega
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := Int.cast_le.mpr hInt
  simpa using hcast

private lemma case_nonpos_exp {x y : ℤ} {ε : ℝ} (hε : (1 : ℝ) / 2 ≤ ε) (hne : y ^ 2 ≠ x ^ 3) :
    ((1 : ℝ) / 2) * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  have h1 := one_le_abs_diff hne
  have hrpow : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ 1 := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Int.cast_zero, abs_zero]
      by_cases hexp0 : (1 : ℝ) / 2 - ε = 0
      · rw [hexp0, Real.rpow_zero]
      · rw [Real.zero_rpow hexp0]; norm_num
    · have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
        have : (1 : ℤ) ≤ |x| := by
          have := abs_pos.mpr hx0
          omega
        exact_mod_cast this
      calc |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε)
          ≤ |(x : ℝ)| ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = 1 := Real.rpow_zero _
  linarith

private lemma case_x_nonpos {x y : ℤ} {ε c : ℝ} (hε : 0 < ε) (hc : c ≤ (1 : ℝ) / 2)
    (hx : x ≤ 0) (hne : y ^ 2 ≠ x ^ 3) :
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  have h1 := one_le_abs_diff hne
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Int.cast_zero, abs_zero] at h1 ⊢
    have hrpow : (0 : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 1 := by
      by_cases hexp0 : (1 : ℝ) / 2 - ε = 0
      · rw [hexp0, Real.rpow_zero]
      · rw [Real.zero_rpow hexp0]; norm_num
    have hnonneg : (0 : ℝ) ≤ (0 : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (le_refl 0) _
    calc c * (0 : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ ((1 : ℝ) / 2) * (0 : ℝ) ^ ((1 : ℝ) / 2 - ε) := mul_le_mul_of_nonneg_right hc hnonneg
      _ ≤ ((1 : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hrpow (by norm_num)
      _ < 1 := by norm_num
      _ ≤ |(y : ℝ) ^ 2 - (0 : ℝ) ^ 3| := h1
  · have hx_neg : x ≤ -1 := by omega
    have ha1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      have : (1 : ℤ) ≤ |x| := by rw [abs_of_neg (by omega)]; omega
      exact_mod_cast this
    have hxR : (x : ℝ) ≤ -1 := by exact_mod_cast hx_neg
    have habs_eq : |(x : ℝ)| = -(x : ℝ) := abs_of_nonpos (by linarith)
    have hdiff : |(x : ℝ)| ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      have hxsq : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
      have hcube : -(x : ℝ) ≤ -((x : ℝ) ^ 3) := by
        have : -((x : ℝ) ^ 3) = (-(x : ℝ)) * (x : ℝ) ^ 2 := by ring
        nlinarith
      have hnonneg_expr : (0 : ℝ) ≤ (y : ℝ) ^ 2 - (x : ℝ) ^ 3 := by
        have hy2 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
        linarith
      rw [abs_of_nonneg hnonneg_expr, habs_eq]
      have hy2 : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hrpow_le : |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ |(x : ℝ)| := by
      calc |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε)
          ≤ |(x : ℝ)| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
        _ = |(x : ℝ)| := Real.rpow_one _
    have hnonneg : 0 ≤ |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (abs_nonneg _) _
    have hmul : c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) ≤ ((1 : ℝ) / 2) * |(x : ℝ)| := by nlinarith
    linarith

private lemma case_y_zero {x : ℤ} {ε c : ℝ} (hε : 0 < ε) (hc : c ≤ (1 : ℝ) / 2) (hx : 0 < x) :
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(0 : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ x by omega)
  have habs : |(x : ℝ)| = (x : ℝ) := abs_of_pos (by linarith)
  have hrpow : (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (x : ℝ) := by
    calc (x : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (x : ℝ) := Real.rpow_one _
  have hnonneg : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (by linarith) _
  have hcube : (x : ℝ) ≤ |(0 : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    have h1 : (0 : ℝ) ^ 2 - (x : ℝ) ^ 3 = -((x : ℝ) ^ 3) := by ring
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]
    have hxsq : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
    have hx3 : (x : ℝ) ^ 3 = (x : ℝ) * (x : ℝ) ^ 2 := by ring
    nlinarith
  rw [habs]
  have hmul : c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ ((1 : ℝ) / 2) * (x : ℝ) := by
    calc c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) := mul_le_mul_of_nonneg_right hc hnonneg
      _ ≤ ((1 : ℝ) / 2) * (x : ℝ) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
  calc c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε)
      ≤ ((1 : ℝ) / 2) * (x : ℝ) := hmul
    _ < (x : ℝ) := by linarith
    _ ≤ |(0 : ℝ) ^ 2 - (x : ℝ) ^ 3| := hcube

/-- Positive non-square even `x` and positive `y` with `0 < ε < 1/2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 2 → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → Even x → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) → y ^ 2 ≠ x ^ 3 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|

/-- Positive non-square odd `x` and positive `y` with `0 < ε < 1/2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 2 → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
    0 < x → 0 < y → Odd x → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) → y ^ 2 ≠ x ^ 3 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|

theorem main : H1 → H2 → OMA.R_wp_marshall_hall_s_conjecture_R1.H2 := by
  intro h1 h2 ε hε
  by_cases hbig : (1 : ℝ) / 2 ≤ ε
  · exact ⟨(1 : ℝ) / 2, by norm_num, fun x y _ hne => case_nonpos_exp hbig hne⟩
  · have hlt : ε < (1 : ℝ) / 2 := lt_of_not_ge hbig
    obtain ⟨c₁, hc₁, hb₁⟩ := h1 ε hε hlt
    obtain ⟨c₂, hc₂, hb₂⟩ := h2 ε hε hlt
    let c : ℝ := min ((1 : ℝ) / 2) (min c₁ c₂)
    have hc_pos : 0 < c := lt_min (by norm_num) (lt_min hc₁ hc₂)
    refine ⟨c, hc_pos, fun x y hnsq hne => ?_⟩
    by_cases hx : x ≤ 0
    · exact case_x_nonpos hε (min_le_left _ _) hx hne
    · have hxpos : 0 < x := by omega
      by_cases hy0 : y = 0
      · subst hy0
        have h0 := case_y_zero (c := c) hε (min_le_left _ _) hxpos
        simpa using h0
      · let y' : ℤ := |y|
        have hy'pos : 0 < y' := abs_pos.mpr hy0
        have hy'sq : y' ^ 2 = y ^ 2 := sq_abs y
        have hy'sqR : (y' : ℝ) ^ 2 = (y : ℝ) ^ 2 := by exact_mod_cast hy'sq
        have hne' : y' ^ 2 ≠ x ^ 3 := by rwa [hy'sq]
        have hnonneg : 0 ≤ |(x : ℝ)| ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg (abs_nonneg _) _
        rw [← hy'sqR]
        rcases Int.even_or_odd x with hev | hodd
        · have hc_le : c ≤ c₁ := le_trans (min_le_right _ _) (min_le_left _ _)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc_le hnonneg)
            (hb₁ x y' hxpos hy'pos hev hnsq hne')
        · have hc_le : c ≤ c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc_le hnonneg)
            (hb₂ x y' hxpos hy'pos hodd hnsq hne')

end OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R3
