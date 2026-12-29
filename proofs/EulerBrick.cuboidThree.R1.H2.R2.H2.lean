import OMAReductions.R_EulerBrick_cuboidThree_R1_H2_R2

-- Proof EulerBrick.cuboidThree.R1.H2.R2.H2: ultrametric norm trichotomy for all primes p
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_EulerBrick_cuboidThree_R1_H2_R2_H2

private lemma sq_close {K : Type*} [NormedField K] [IsUltrametricDist K]
    {z m : K} (hm : 0 < ‖m‖) (h : ‖z - m‖ < ‖m‖ ∨ ‖z + m‖ < ‖m‖) :
    ‖z ^ 2 - m ^ 2‖ < ‖m‖ ^ 2 := by
  have hsq : ∀ {w : K}, ‖w - m‖ < ‖m‖ → ‖w ^ 2 - m ^ 2‖ < ‖m‖ ^ 2 := by
    intro w hw
    have hsum_le : ‖w + m‖ ≤ ‖m‖ := by
      have : w + m = (w - m) + (m + m) := by ring
      rw [this]
      calc ‖(w - m) + (m + m)‖ ≤ max ‖w - m‖ ‖m + m‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖m‖ (max ‖m‖ ‖m‖) := max_le_max hw.le (IsUltrametricDist.norm_add_le_max _ _)
        _ = ‖m‖ := by simp
    have hfac : w ^ 2 - m ^ 2 = (w - m) * (w + m) := by ring
    rw [hfac, norm_mul]
    calc ‖w - m‖ * ‖w + m‖ ≤ ‖w - m‖ * ‖m‖ := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ < ‖m‖ * ‖m‖ := mul_lt_mul_of_pos_right hw hm
      _ = ‖m‖ ^ 2 := (sq _).symm
  rcases h with h1 | h2
  · exact hsq h1
  · have hw : ‖-z - m‖ < ‖m‖ := by
      have : -z - m = -(z + m) := by ring
      rw [this, norm_neg]; exact h2
    have := hsq hw
    rwa [neg_sq] at this

private lemma factor_close {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a1 a2 a3 m1 m2 m3 : K}
    (hm1 : 0 < ‖m1‖) (hm2 : 0 < ‖m2‖) (hm3 : 0 < ‖m3‖)
    (h1 : ‖a1 - m1‖ < ‖m1‖ ∨ ‖a1 + m1‖ < ‖m1‖)
    (h2 : ‖a2 - m2‖ < ‖m2‖ ∨ ‖a2 + m2‖ < ‖m2‖)
    (h3 : ‖a3 - m3‖ < ‖m3‖ ∨ ‖a3 + m3‖ < ‖m3‖) :
    ‖(a1 * a2 * a3) ^ 2 - (m1 * m2 * m3) ^ 2‖ < ‖m1 * m2 * m3‖ ^ 2 := by
  have hmul : ∀ {x y mx my : K}, 0 < ‖mx‖ → 0 < ‖my‖ →
      ‖x ^ 2 - mx ^ 2‖ < ‖mx‖ ^ 2 → ‖y ^ 2 - my ^ 2‖ < ‖my‖ ^ 2 →
      ‖(x * y) ^ 2 - (mx * my) ^ 2‖ < ‖mx * my‖ ^ 2 := by
    intro x y mx my hmx hmy hx hy
    have hxn : ‖x ^ 2‖ ≤ ‖mx ^ 2‖ := by
      have : x ^ 2 = (x ^ 2 - mx ^ 2) + mx ^ 2 := by ring
      rw [this]
      calc ‖(x ^ 2 - mx ^ 2) + mx ^ 2‖ ≤ max ‖x ^ 2 - mx ^ 2‖ ‖mx ^ 2‖ :=
            IsUltrametricDist.norm_add_le_max _ _
        _ ≤ ‖mx ^ 2‖ := max_le (by simpa [norm_pow] using hx.le) le_rfl
    have heq : (x * y) ^ 2 - (mx * my) ^ 2 =
        x ^ 2 * (y ^ 2 - my ^ 2) + (x ^ 2 - mx ^ 2) * my ^ 2 := by ring
    rw [heq, norm_mul, mul_pow]
    calc ‖x ^ 2 * (y ^ 2 - my ^ 2) + (x ^ 2 - mx ^ 2) * my ^ 2‖
        ≤ max ‖x ^ 2 * (y ^ 2 - my ^ 2)‖ ‖(x ^ 2 - mx ^ 2) * my ^ 2‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < ‖mx‖ ^ 2 * ‖my‖ ^ 2 := by
          refine max_lt ?_ ?_
          · rw [norm_mul]
            have h1' : ‖x ^ 2‖ ≤ ‖mx‖ ^ 2 := by simpa [norm_pow] using hxn
            calc ‖x ^ 2‖ * ‖y ^ 2 - my ^ 2‖ ≤ ‖mx‖ ^ 2 * ‖y ^ 2 - my ^ 2‖ :=
                  mul_le_mul_of_nonneg_right h1' (norm_nonneg _)
              _ < ‖mx‖ ^ 2 * ‖my‖ ^ 2 := mul_lt_mul_of_pos_left hy (pow_pos hmx 2)
          · rw [norm_mul, norm_pow]
            exact mul_lt_mul_of_pos_right hx (pow_pos hmy 2)
  have h12 := hmul hm1 hm2 (sq_close hm1 h1) (sq_close hm2 h2)
  exact hmul (by rw [norm_mul]; positivity) hm3 h12 (sq_close hm3 h3)

end OMA.P_EulerBrick_cuboidThree_R1_H2_R2_H2

open OMA.P_EulerBrick_cuboidThree_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R1_H2_R2.H2 := by
  intro p _ x A B C hzero
  by_contra hne
  push Not at hne
  obtain ⟨hA, hB, hC⟩ := hne
  let mA := if ‖A‖ < ‖x‖ then x else A
  let mB := if ‖B‖ < ‖x‖ then x else B
  let mC := if ‖C‖ < ‖x‖ then x else C
  have hpair : ∀ (Y : PadicAlgCl p), ‖x‖ ≠ ‖Y‖ →
      let m := if ‖Y‖ < ‖x‖ then x else Y
      0 < ‖m‖ ∧ (‖(x - Y) - m‖ < ‖m‖ ∨ ‖(x - Y) + m‖ < ‖m‖) ∧
        (‖(x + Y) - m‖ < ‖m‖ ∨ ‖(x + Y) + m‖ < ‖m‖) := by
    intro Y hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · simp only [not_lt_of_gt hlt, ↓reduceIte]
      have hpos : 0 < ‖Y‖ := lt_of_le_of_lt (norm_nonneg x) hlt
      refine ⟨hpos, Or.inr ?_, Or.inl ?_⟩
      · simpa [sub_eq_add_neg, add_assoc] using hlt
      · simpa [add_sub_cancel_right] using hlt
    · simp only [hgt, ↓reduceIte]
      have hpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg Y) hgt
      refine ⟨hpos, Or.inl ?_, Or.inl ?_⟩
      · simpa [sub_sub_cancel_left, norm_neg] using hgt
      · simpa [add_sub_cancel_left] using hgt
  obtain ⟨hmA, hAm, hAp⟩ := hpair A hA
  obtain ⟨hmB, hBm, hBp⟩ := hpair B hB
  obtain ⟨hmC, hCm, hCp⟩ := hpair C hC
  let M : PadicAlgCl p := mA * mB * mC
  have hMpos : 0 < ‖M‖ := by
    simp only [M, norm_mul]; positivity
  have hu := factor_close hmA hmB hmC hAm hBp hCp
  have hv := factor_close hmB hmA hmC hBm hAp hCp
  have hw := factor_close hmC hmA hmB hCm hAp hBp
  have hM2 : ‖mB * mA * mC‖ = ‖M‖ := by simp only [M]; ring_nf
  have hM3 : ‖mC * mA * mB‖ = ‖M‖ := by simp only [M]; ring_nf
  have hv' : ‖((x - B) * (x + A) * (x + C)) ^ 2 - M ^ 2‖ < ‖M‖ ^ 2 := by
    have : (mB * mA * mC) ^ 2 = M ^ 2 := by simp only [M]; ring
    rw [this, hM2] at hv; exact hv
  have hw' : ‖((x - C) * (x + A) * (x + B)) ^ 2 - M ^ 2‖ < ‖M‖ ^ 2 := by
    have : (mC * mA * mB) ^ 2 = M ^ 2 := by simp only [M]; ring
    rw [this, hM3] at hw; exact hw
  have hsum : ‖M ^ 2‖ < ‖M‖ ^ 2 := by
    have heq : M ^ 2 = -((((x - A) * (x + B) * (x + C)) ^ 2 - M ^ 2) +
        (((x - B) * (x + A) * (x + C)) ^ 2 - M ^ 2) -
        (((x - C) * (x + A) * (x + B)) ^ 2 - M ^ 2)) := by
      linear_combination hzero
    rw [heq, norm_neg]
    calc ‖((((x - A) * (x + B) * (x + C)) ^ 2 - M ^ 2) +
            (((x - B) * (x + A) * (x + C)) ^ 2 - M ^ 2)) -
            (((x - C) * (x + A) * (x + B)) ^ 2 - M ^ 2)‖
        ≤ max ‖(((x - A) * (x + B) * (x + C)) ^ 2 - M ^ 2) +
            (((x - B) * (x + A) * (x + C)) ^ 2 - M ^ 2)‖
            ‖-(((x - C) * (x + A) * (x + B)) ^ 2 - M ^ 2)‖ := by
          rw [sub_eq_add_neg]; exact IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (max ‖((x - A) * (x + B) * (x + C)) ^ 2 - M ^ 2‖
            ‖((x - B) * (x + A) * (x + C)) ^ 2 - M ^ 2‖)
            ‖((x - C) * (x + A) * (x + B)) ^ 2 - M ^ 2‖ := by
          rw [norm_neg]; exact max_le_max (IsUltrametricDist.norm_add_le_max _ _) le_rfl
      _ < ‖M‖ ^ 2 := max_lt (max_lt hu hv') hw'
  rw [norm_pow] at hsum
  exact lt_irrefl _ hsum

