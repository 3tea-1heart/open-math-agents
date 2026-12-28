import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1

-- Step finance-berry-two-armed-bandit.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @theoppositeface
-- Proves Theorem 2 (large second-arm mass regime): no sign change from a tie is possible.

namespace OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1

open OMA.S_finance_berry_two_armed_bandit

private noncomputable def gap (k : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst k a b c d - pullSecond k a b c d

private lemma max_eq_right_add (x y : ℝ) : max x y = y + max (x - y) 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring

private lemma max_eq_left_sub_min (x y : ℝ) : max x y = x - min (x - y) 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right (sub_nonneg.mpr h), sub_zero]

private lemma gap_zero (a b c d : ℝ) :
    gap 0 a b c d = a / (a + b) - c / (c + d) := by
  simp [gap, pullFirst, pullSecond, value]

private lemma exchange (k : ℕ) {a b c d : ℝ} (hs : 0 < a + b) (ht : 0 < c + d) :
    gap (k + 1) a b c d =
      a / (a + b) * max (gap k (a + 1) b c d) 0 +
      b / (a + b) * max (gap k a (b + 1) c d) 0 +
      c / (c + d) * min (gap k a b (c + 1) d) 0 +
      d / (c + d) * min (gap k a b c (d + 1)) 0 := by
  have hs0 : a + b ≠ 0 := ne_of_gt hs
  have ht0 : c + d ≠ 0 := ne_of_gt ht
  have hv1 : ∀ u v x y : ℝ, value (k + 1) u v x y =
      pullSecond k u v x y + max (gap k u v x y) 0 := fun u v x y => by
    change max (pullFirst k u v x y) (pullSecond k u v x y) = _
    rw [max_eq_right_add]; rfl
  have hv2 : ∀ u v x y : ℝ, value (k + 1) u v x y =
      pullFirst k u v x y - min (gap k u v x y) 0 := fun u v x y => by
    change max (pullFirst k u v x y) (pullSecond k u v x y) = _
    rw [max_eq_left_sub_min]; rfl
  have hpf : pullFirst (k + 1) a b c d =
      a / (a + b) * (1 + pullSecond k (a + 1) b c d + max (gap k (a + 1) b c d) 0) +
      b / (a + b) * (pullSecond k a (b + 1) c d + max (gap k a (b + 1) c d) 0) := by
    simp only [pullFirst, hv1]; ring
  have hps : pullSecond (k + 1) a b c d =
      c / (c + d) * (1 + pullFirst k a b (c + 1) d - min (gap k a b (c + 1) d) 0) +
      d / (c + d) * (pullFirst k a b c (d + 1) - min (gap k a b c (d + 1)) 0) := by
    simp only [pullSecond, hv2]; ring
  change pullFirst (k + 1) a b c d - pullSecond (k + 1) a b c d = _
  rw [hpf, hps]
  simp only [pullFirst, pullSecond]
  field_simp [hs0, ht0]
  ring

private lemma delta_nonneg_step (k : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : gap k (a + 1) b c d ≤ gap (k + 1) (a + 1) b c d)
    (h2 : gap k a (b + 1) c d ≤ gap (k + 1) a (b + 1) c d)
    (h3 : gap k a b (c + 1) d ≤ gap (k + 1) a b (c + 1) d)
    (h4 : gap k a b c (d + 1) ≤ gap (k + 1) a b c (d + 1)) :
    gap (k + 1) a b c d ≤ gap (k + 2) a b c d := by
  have hs : 0 < a + b := by linarith
  have ht : 0 < c + d := by linarith
  rw [exchange k hs ht, exchange (k + 1) hs ht]
  have m1 : a / (a + b) * max (gap k (a + 1) b c d) 0 ≤
      a / (a + b) * max (gap (k + 1) (a + 1) b c d) 0 :=
    mul_le_mul_of_nonneg_left (max_le_max_right 0 h1) (div_nonneg (le_of_lt ha) (le_of_lt hs))
  have m2 : b / (a + b) * max (gap k a (b + 1) c d) 0 ≤
      b / (a + b) * max (gap (k + 1) a (b + 1) c d) 0 :=
    mul_le_mul_of_nonneg_left (max_le_max_right 0 h2) (div_nonneg (le_of_lt hb) (le_of_lt hs))
  have m3 : c / (c + d) * min (gap k a b (c + 1) d) 0 ≤
      c / (c + d) * min (gap (k + 1) a b (c + 1) d) 0 :=
    mul_le_mul_of_nonneg_left (min_le_min_right 0 h3) (div_nonneg (le_of_lt hc) (le_of_lt ht))
  have m4 : d / (c + d) * min (gap k a b c (d + 1)) 0 ≤
      d / (c + d) * min (gap (k + 1) a b c (d + 1)) 0 :=
    mul_le_mul_of_nonneg_left (min_le_min_right 0 h4) (div_nonneg (le_of_lt hd) (le_of_lt ht))
  linarith

private lemma delta_nonneg_of_reachable : ∀ (k : ℕ) (a b c d : ℝ),
    0 < a → 0 < b → 0 < c → 0 < d →
    (∀ i₁ i₂ j₁ j₂ : ℕ, i₁ + i₂ + j₁ + j₂ = k →
      gap 0 (a + i₁) (b + i₂) (c + j₁) (d + j₂) ≤
      gap 1 (a + i₁) (b + i₂) (c + j₁) (d + j₂)) →
    gap k a b c d ≤ gap (k + 1) a b c d
  | 0, a, b, c, d, _, _, _, _, h => by
    simpa using h 0 0 0 0 rfl
  | k + 1, a, b, c, d, ha, hb, hc, hd, h => by
    apply delta_nonneg_step k ha hb hc hd
    · apply delta_nonneg_of_reachable k (a + 1) b c d (by linarith) hb hc hd
      intro i₁ i₂ j₁ j₂ hsum
      have := h (i₁ + 1) i₂ j₁ j₂ (by omega)
      push_cast at this ⊢
      convert this using 2 <;> ring
    · apply delta_nonneg_of_reachable k a (b + 1) c d ha (by linarith) hc hd
      intro i₁ i₂ j₁ j₂ hsum
      have := h i₁ (i₂ + 1) j₁ j₂ (by omega)
      push_cast at this ⊢
      convert this using 2 <;> ring
    · apply delta_nonneg_of_reachable k a b (c + 1) d ha hb (by linarith) hd
      intro i₁ i₂ j₁ j₂ hsum
      have := h i₁ i₂ (j₁ + 1) j₂ (by omega)
      push_cast at this ⊢
      convert this using 2 <;> ring
    · apply delta_nonneg_of_reachable k a b c (d + 1) ha hb hc (by linarith)
      intro i₁ i₂ j₁ j₂ hsum
      have := h i₁ i₂ j₁ (j₂ + 1) (by omega)
      push_cast at this ⊢
      convert this using 2 <;> ring

private lemma max_sub_neg_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

private lemma min_eq_neg_max (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h)]; ring

private lemma delta_zero_symm {u v x y : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) :
    gap 1 v u y x - gap 0 v u y x = gap 1 u v x y - gap 0 u v x y := by
  have hU : 0 < u + v := by linarith
  have hW : 0 < x + y := by linarith
  have hU1 : 0 < u + v + 1 := by linarith
  have hW1 : 0 < x + y + 1 := by linarith
  have hU' : 0 < v + u := by linarith
  have hW' : 0 < y + x := by linarith
  rw [exchange 0 hU hW, exchange 0 hU' hW', gap_zero, gap_zero,
      gap_zero, gap_zero, gap_zero, gap_zero, gap_zero, gap_zero, gap_zero, gap_zero]
  set r := u / (u + v)
  set z := x / (x + y)
  have h1r : v / (u + v) = 1 - r := by simp only [r]; field_simp [ne_of_gt hU]; ring
  have h1z : y / (x + y) = 1 - z := by simp only [z]; field_simp [ne_of_gt hW]; ring
  have hvU : v / (v + u) = 1 - r := by rw [add_comm v u]; exact h1r
  have huU : u / (v + u) = r := by rw [add_comm v u]
  have hyW : y / (y + x) = 1 - z := by rw [add_comm y x]; exact h1z
  have hxW : x / (y + x) = z := by rw [add_comm y x]
  have ha1 : (v + 1) / (v + 1 + u) - y / (y + x) = -(u / (u + (v + 1)) - x / (x + y)) := by
    field_simp [ne_of_gt hU1, ne_of_gt hW, show v + 1 + u ≠ 0 by linarith,
                show u + (v + 1) ≠ 0 by linarith, show y + x ≠ 0 by linarith]; ring
  have ha2 : v / (v + (u + 1)) - y / (y + x) = -((u + 1) / (u + 1 + v) - x / (x + y)) := by
    field_simp [ne_of_gt hU1, ne_of_gt hW, show v + (u + 1) ≠ 0 by linarith,
                show u + 1 + v ≠ 0 by linarith, show y + x ≠ 0 by linarith]; ring
  have hb1 : v / (v + u) - (y + 1) / (y + 1 + x) = -(u / (u + v) - x / (x + (y + 1))) := by
    field_simp [ne_of_gt hU, ne_of_gt hW1, show v + u ≠ 0 by linarith,
                show y + 1 + x ≠ 0 by linarith, show x + (y + 1) ≠ 0 by linarith]; ring
  have hb2 : v / (v + u) - y / (y + (x + 1)) = -(u / (u + v) - (x + 1) / (x + 1 + y)) := by
    field_simp [ne_of_gt hU, ne_of_gt hW1, show v + u ≠ 0 by linarith,
                show y + (x + 1) ≠ 0 by linarith, show x + 1 + y ≠ 0 by linarith]; ring
  rw [ha1, ha2, hb1, hb2, h1r, h1z, hvU, huU, hyW, hxW]
  simp only [min_eq_neg_max, neg_neg]
  set A1 := (u + 1) / (u + 1 + v) - x / (x + y)
  set A2 := u / (u + (v + 1)) - x / (x + y)
  set B1 := u / (u + v) - (x + 1) / (x + 1 + y)
  set B2 := u / (u + v) - x / (x + (y + 1))
  have hA1 := max_sub_neg_max A1
  have hA2 := max_sub_neg_max A2
  have hB1 := max_sub_neg_max B1
  have hB2 := max_sub_neg_max B2
  have hEA : r * A1 + (1 - r) * A2 = r - z := by
    simp only [A1, A2, r, z]
    field_simp [ne_of_gt hU, ne_of_gt hW, show u + 1 + v ≠ 0 by linarith,
                show u + (v + 1) ≠ 0 by linarith]
    ring
  have hEB : z * B1 + (1 - z) * B2 = r - z := by
    simp only [B1, B2, r, z]
    field_simp [ne_of_gt hU, ne_of_gt hW, show x + 1 + y ≠ 0 by linarith,
                show x + (y + 1) ≠ 0 by linarith]
    ring
  linear_combination -r * hA1 - (1 - r) * hA2 - z * hB1 - (1 - z) * hB2 - hEA - hEB

private lemma delta_zero_nonneg_of_le {u v x y : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hrz : u / (u + v) ≤ x / (x + y))
    (hW : (u + v + 1) * max (u / v) (v / u) ≤ x + y) :
    gap 0 u v x y ≤ gap 1 u v x y := by
  set U := u + v
  set W := x + y
  set r := u / U
  set z := x / W
  have hU : 0 < U := by linarith
  have hW0 : 0 < W := by linarith
  have hU1 : 0 < U + 1 := by linarith
  have hW1 : 0 < W + 1 := by linarith
  have hr0 : 0 < r := div_pos hu hU
  have hr1 : r < 1 := by rw [div_lt_one hU]; linarith
  have hz0 : 0 < z := div_pos hx hW0
  have hz1 : z < 1 := by rw [div_lt_one hW0]; linarith
  have h1r : v / U = 1 - r := by simp only [r, U]; field_simp [ne_of_gt hU]; ring
  have h1z : y / W = 1 - z := by simp only [z, W]; field_simp [ne_of_gt hW0]; ring
  set e := z - r
  have he : 0 ≤ e := by linarith
  have h_eq : gap 1 u v x y - gap 0 u v x y =
      r * max ((1 - r) / (U + 1) - e) 0 - (1 - z) * max (z / (W + 1) - e) 0 := by
    rw [exchange 0 hU hW0, gap_zero, gap_zero, gap_zero, gap_zero, gap_zero]
    change r * max ((u + 1) / (u + 1 + v) - z) 0 +
      v / U * max (u / (u + (v + 1)) - z) 0 +
      z * min (r - (x + 1) / (x + 1 + y)) 0 +
      y / W * min (r - x / (x + (y + 1))) 0 - (r - z) = _
    rw [h1r, h1z]
    have t1 : (u + 1) / (u + 1 + v) - z = (1 - r) / (U + 1) - e := by
      simp only [r, z, e, U]
      field_simp [ne_of_gt hU, ne_of_gt hW0, ne_of_gt hU1, show u + 1 + v ≠ 0 by linarith]; ring
    have t2 : u / (u + (v + 1)) - z ≤ 0 := by
      have : u / (u + (v + 1)) ≤ r := by
        simp only [r, U]
        rw [div_le_div_iff₀ (by linarith) hU]; nlinarith
      linarith
    have t3 : r - (x + 1) / (x + 1 + y) = -e - (1 - z) / (W + 1) := by
      simp only [r, z, e, W]
      field_simp [ne_of_gt hU, ne_of_gt hW0, ne_of_gt hW1, show x + 1 + y ≠ 0 by linarith]; ring
    have t3_le : -e - (1 - z) / (W + 1) ≤ 0 := by
      have : 0 ≤ (1 - z) / (W + 1) := div_nonneg (by linarith) (le_of_lt hW1)
      linarith
    have t4 : r - x / (x + (y + 1)) = z / (W + 1) - e := by
      simp only [r, z, e, W]
      field_simp [ne_of_gt hU, ne_of_gt hW0, ne_of_gt hW1, show x + (y + 1) ≠ 0 by linarith]; ring
    have hmin_sub : min (z / (W + 1) - e) 0 = (z / (W + 1) - e) - max (z / (W + 1) - e) 0 := by
      rcases le_total (z / (W + 1) - e) 0 with h | h
      · rw [min_eq_left h, max_eq_right h, sub_zero]
      · rw [min_eq_right h, max_eq_left h, sub_self]
    rw [t1, max_eq_right t2, t3, min_eq_left t3_le, t4, hmin_sub]
    have hcancel : z * (-e - (1 - z) / (W + 1)) + (1 - z) * (z / (W + 1) - e) = -e := by
      field_simp [ne_of_gt hW1]; ring
    linarith
  suffices 0 ≤ gap 1 u v x y - gap 0 u v x y by linarith
  rw [h_eq]
  rcases le_or_gt (z / (W + 1)) e with hze | hze
  · rw [max_eq_right (by linarith : z / (W + 1) - e ≤ 0), mul_zero, sub_zero]
    exact mul_nonneg (le_of_lt hr0) (le_max_right _ _)
  · have hW_ge_uv : (U + 1) * (u / v) ≤ W :=
      le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hU1)) hW
    have hru_eq : r / (1 - r) = u / v := by
      simp only [r, U]; field_simp [ne_of_gt hU, ne_of_gt hv, show U - u ≠ 0 by linarith]; ring
    have hrW : r / W ≤ (1 - r) / (U + 1) := by
      rw [div_le_div_iff₀ hW0 hU1]
      have : (U + 1) * (r / (1 - r)) ≤ W := by rw [hru_eq]; exact hW_ge_uv
      have h1r0 : 0 < 1 - r := by linarith
      have := (mul_le_mul_iff_of_pos_right h1r0).mpr this
      field_simp [ne_of_gt h1r0] at this
      linarith
    have hzW : z / (W + 1) < r / W := by
      have h1 : z - r < z / (W + 1) := hze
      have h2 : z * W / (W + 1) < r := by
        have : z * W / (W + 1) = z - z / (W + 1) := by field_simp [ne_of_gt hW1]; ring
        linarith
      rw [div_lt_div_iff₀ hW1 hW0]
      have := (mul_lt_mul_iff_of_pos_right hW1).mpr h2
      field_simp [ne_of_gt hW1] at this
      linarith
    have hle_diff : z / (W + 1) - e ≤ (1 - r) / (U + 1) - e := by linarith
    have hpos1 : 0 ≤ (1 - r) / (U + 1) - e := by linarith
    have hpos2 : 0 ≤ z / (W + 1) - e := by linarith
    rw [max_eq_left hpos1, max_eq_left hpos2]
    rcases le_or_gt (1 - z) r with hrz2 | hrz2
    · have : (1 - z) * (z / (W + 1) - e) ≤ r * ((1 - r) / (U + 1) - e) :=
        mul_le_mul hrz2 hle_diff hpos2 (le_of_lt hr0)
      linarith
    · have hmax1 : 1 ≤ max (u / v) (v / u) := by
        rcases le_total u v with huv | huv
        · exact le_trans (by rw [one_le_div hu]; exact huv) (le_max_right _ _)
        · exact le_trans (by rw [one_le_div hv]; exact huv) (le_max_left _ _)
      have hWU : U + 1 ≤ W := by nlinarith
      have hident : r * ((1 - r) / (U + 1) - e) - (1 - z) * (z / (W + 1) - e) =
          r * (1 - r) * (1 / (U + 1) - 1 / (W + 1)) + W / (W + 1) * (1 - r - z) * e := by
        have hz_eq : z = r + e := by simp only [e]; ring
        rw [hz_eq]
        field_simp [ne_of_gt hU1, ne_of_gt hW1]
        ring
      rw [hident]
      have term1 : 0 ≤ r * (1 - r) * (1 / (U + 1) - 1 / (W + 1)) := by
        apply mul_nonneg (mul_nonneg (le_of_lt hr0) (by linarith))
        have : 1 / (W + 1) ≤ 1 / (U + 1) := one_div_le_one_div_of_le hU1 (by linarith)
        linarith
      have term2 : 0 ≤ W / (W + 1) * (1 - r - z) * e :=
        mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hW0) (le_of_lt hW1)) (by linarith)) he
      linarith

private lemma delta_zero_nonneg {u v x y : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hW : (u + v + 1) * max (u / v) (v / u) ≤ x + y) :
    gap 0 u v x y ≤ gap 1 u v x y := by
  rcases le_total (u / (u + v)) (x / (x + y)) with h | h
  · exact delta_zero_nonneg_of_le hu hv hx hy h hW
  · have hle : v / (v + u) ≤ y / (y + x) := by
      have h1 : u / (u + v) + v / (v + u) = 1 := by
        field_simp [show u + v ≠ 0 by linarith, show v + u ≠ 0 by linarith]; ring
      have h2 : x / (x + y) + y / (y + x) = 1 := by
        field_simp [show x + y ≠ 0 by linarith, show y + x ≠ 0 by linarith]; ring
      linarith
    have hW' : (v + u + 1) * max (v / u) (u / v) ≤ y + x := by
      rw [add_comm v u, add_comm y x, max_comm]; exact hW
    have hsym := delta_zero_symm hu hv hx hy
    have hres := delta_zero_nonneg_of_le hv hu hy hx hle hW'
    linarith

private theorem prove_H1 :
    OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n p s c d hn hp hp1 hs hc hd hpq hst
  dsimp only
  intro hT htie hneg
  set a := p * (s + 1)
  set b := (1 - p) * (s + 1)
  have ha : 0 < a := mul_pos hp (by linarith)
  have hb : 0 < b := mul_pos (by linarith) (by linarith)
  have hab : a + b = s + 1 := by simp only [a, b]; ring
  have hdelta : gap (n + 1) a b c d ≤ gap (n + 2) a b c d := by
    apply delta_nonneg_of_reachable (n + 1) a b c d ha hb hc hd
    intro i₁ i₂ j₁ j₂ hsum
    have hi₁ : (i₁ : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : i₁ ≤ n + 1)
    have hi₂ : (i₂ : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : i₂ ≤ n + 1)
    have hi12 : (i₁ : ℝ) + (i₂ : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : i₁ + i₂ ≤ n + 1)
    have hu : 0 < a + i₁ := by positivity
    have hv : 0 < b + i₂ := by positivity
    have hx : 0 < c + j₁ := by positivity
    have hy : 0 < d + j₂ := by positivity
    apply delta_zero_nonneg hu hv hx hy
    have hU : a + i₁ + (b + i₂) + 1 ≤ (s + 1) + (n + 1 : ℝ) + 1 := by linarith
    have hratio1 : (a + i₁) / (b + i₂) ≤ (a + (n + 1 : ℝ)) / b := by
      rw [div_le_div_iff₀ hv hb]
      nlinarith [show (0 : ℝ) ≤ i₂ by positivity]
    have hratio2 : (b + i₂) / (a + i₁) ≤ (b + (n + 1 : ℝ)) / a := by
      rw [div_le_div_iff₀ hu ha]
      nlinarith [show (0 : ℝ) ≤ i₁ by positivity]
    have hmax : max ((a + i₁) / (b + i₂)) ((b + i₂) / (a + i₁)) ≤
        max ((a + (n + 1 : ℝ)) / b) ((b + (n + 1 : ℝ)) / a) :=
      max_le_max hratio1 hratio2
    have hmax_nonneg : 0 ≤ max ((a + i₁) / (b + i₂)) ((b + i₂) / (a + i₁)) :=
      le_trans (div_nonneg (le_of_lt hu) (le_of_lt hv)) (le_max_left _ _)
    have hprod : (a + i₁ + (b + i₂) + 1) * max ((a + i₁) / (b + i₂)) ((b + i₂) / (a + i₁)) ≤
        ((s + 1) + (n + 1 : ℝ) + 1) * max ((a + (n + 1 : ℝ)) / b) ((b + (n + 1 : ℝ)) / a) :=
      mul_le_mul hU hmax hmax_nonneg (by positivity)
    have hWge : c + d ≤ c + j₁ + (d + j₂) := by
      have : (0 : ℝ) ≤ (j₁ : ℝ) + (j₂ : ℝ) := by positivity
      linarith
    exact le_trans (le_trans hprod hT) hWge
  exfalso
  change gap (n + 1) a b c d = 0 at htie
  change gap (n + 2) a b c d < 0 at hneg
  linarith

end OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1.prove_H1
