import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1

-- Step finance-berry-two-armed-bandit.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @theoppositeface
-- Proves Lemma 3 and Theorem 4 (close-masses regime): Lipschitz control against the tie margin C_n.

namespace OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H2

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

private lemma swap_value : ∀ (k : ℕ) (a b c d : ℝ), value k a b c d = value k c d a b
  | 0, _, _, _, _ => rfl
  | k + 1, a, b, c, d => by
    simp only [value]
    rw [swap_value k (a + 1) b c d, swap_value k a (b + 1) c d,
        swap_value k a b (c + 1) d, swap_value k a b c (d + 1), max_comm]

private lemma gap_diag (k : ℕ) (a b : ℝ) : gap k a b a b = 0 := by
  simp only [gap, pullFirst, pullSecond]
  rw [swap_value k (a + 1) b a b, swap_value k a (b + 1) a b]
  ring

private lemma convex_le {p q x y u v : ℝ}
    (hp : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q)
    (hxy : y ≤ x) (hxu : x ≤ u) (hyv : y ≤ v) :
    p * x + (1 - p) * y ≤ q * u + (1 - q) * v := by
  nlinarith

private lemma monotone_gap : ∀ (k : ℕ) {a b c d a' b' c' d' : ℝ},
    0 < a → 0 < b → 0 < c → 0 < d → 0 < a' → 0 < b' → 0 < c' → 0 < d' →
    a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' →
    gap k a b c d ≤ gap k a' b' c' d'
  | 0, a, b, c, d, a', b', c', d', ha, hb, hc, hd, ha', hb', hc', hd', h1, h2, h3, h4 => by
    rw [gap_zero, gap_zero]
    have hA : a / (a + b) ≤ a' / (a' + b') := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hB : c' / (c' + d') ≤ c / (c + d) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  | k + 1, a, b, c, d, a', b', c', d', ha, hb, hc, hd, ha', hb', hc', hd', h1, h2, h3, h4 => by
    have hs : 0 < a + b := by linarith
    have ht : 0 < c + d := by linarith
    have hs' : 0 < a' + b' := by linarith
    have ht' : 0 < c' + d' := by linarith
    rw [exchange k hs ht, exchange k hs' ht']
    have hb_eq : b / (a + b) = 1 - a / (a + b) := by field_simp [ne_of_gt hs]; ring
    have hb'_eq : b' / (a' + b') = 1 - a' / (a' + b') := by field_simp [ne_of_gt hs']; ring
    have hc_eq : c / (c + d) = 1 - d / (c + d) := by field_simp [ne_of_gt ht]; ring
    have hc'_eq : c' / (c' + d') = 1 - d' / (c' + d') := by field_simp [ne_of_gt ht']; ring
    rw [hb_eq, hb'_eq, hc_eq, hc'_eq]
    have hA : a / (a + b) * max (gap k (a + 1) b c d) 0 +
        (1 - a / (a + b)) * max (gap k a (b + 1) c d) 0 ≤
        a' / (a' + b') * max (gap k (a' + 1) b' c' d') 0 +
        (1 - a' / (a' + b')) * max (gap k a' (b' + 1) c' d') 0 := by
      apply convex_le
      · exact div_nonneg (le_of_lt ha) (le_of_lt hs)
      · rw [div_le_one hs']; linarith
      · rw [div_le_div_iff₀ hs hs']; nlinarith
      · exact max_le_max_right 0 (monotone_gap k ha (by linarith) hc hd (by linarith) hb hc hd
          (by linarith) (by linarith) le_rfl le_rfl)
      · exact max_le_max_right 0 (monotone_gap k (by linarith) hb hc hd (by linarith) hb' hc' hd'
          (by linarith) h2 h3 h4)
      · exact max_le_max_right 0 (monotone_gap k ha (by linarith) hc hd ha' (by linarith) hc' hd'
          h1 (by linarith) h3 h4)
    have hB : d / (c + d) * min (gap k a b c (d + 1)) 0 +
        (1 - d / (c + d)) * min (gap k a b (c + 1) d) 0 ≤
        d' / (c' + d') * min (gap k a' b' c' (d' + 1)) 0 +
        (1 - d' / (c' + d')) * min (gap k a' b' (c' + 1) d') 0 := by
      apply convex_le
      · exact div_nonneg (le_of_lt hd) (le_of_lt ht)
      · rw [div_le_one ht']; linarith
      · rw [div_le_div_iff₀ ht ht']; nlinarith
      · exact min_le_min_right 0 (monotone_gap k ha hb (by linarith) hd ha hb hc (by linarith)
          le_rfl le_rfl (by linarith) (by linarith))
      · exact min_le_min_right 0 (monotone_gap k ha hb hc (by linarith) ha' hb' hc' (by linarith)
          h1 h2 h3 (by linarith))
      · exact min_le_min_right 0 (monotone_gap k ha hb (by linarith) hd ha' hb' (by linarith) hd'
          h1 h2 (by linarith) h4)
    linarith

private lemma strict_mono_d : ∀ (k : ℕ) {a b c d d' : ℝ},
    0 < a → 0 < b → 0 < c → 0 < d → d < d' →
    gap k a b c d < gap k a b c d'
  | 0, a, b, c, d, d', _, _, hc, hd, hdd' => by
    rw [gap_zero, gap_zero]
    have : c / (c + d') < c / (c + d) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  | k + 1, a, b, c, d, d', ha, hb, hc, hd, hdd' => by
    have hd' : 0 < d' := by linarith
    have hs : 0 < a + b := by linarith
    have ht : 0 < c + d := by linarith
    have ht' : 0 < c + d' := by linarith
    rw [exchange k hs ht, exchange k hs ht']
    have ha1_lt : gap k (a + 1) b c d < gap k (a + 1) b c d' :=
      strict_mono_d k (by linarith) hb hc hd hdd'
    have hb1_le : gap k a (b + 1) c d ≤ gap k a (b + 1) c d' :=
      le_of_lt (strict_mono_d k ha (by linarith) hc hd hdd')
    have hc1_lt : gap k a b (c + 1) d < gap k a b (c + 1) d' :=
      strict_mono_d k ha hb (by linarith) hd hdd'
    have hd1_le : gap k a b c (d + 1) ≤ gap k a b c (d' + 1) :=
      le_of_lt (strict_mono_d k ha hb hc (by linarith) (by linarith))
    have hA_le : a / (a + b) * max (gap k (a + 1) b c d) 0 +
        b / (a + b) * max (gap k a (b + 1) c d) 0 ≤
        a / (a + b) * max (gap k (a + 1) b c d') 0 +
        b / (a + b) * max (gap k a (b + 1) c d') 0 := by
      have m1 : a / (a + b) * max (gap k (a + 1) b c d) 0 ≤
          a / (a + b) * max (gap k (a + 1) b c d') 0 :=
        mul_le_mul_of_nonneg_left (max_le_max_right 0 (le_of_lt ha1_lt)) (div_nonneg (le_of_lt ha) (le_of_lt hs))
      have m2 : b / (a + b) * max (gap k a (b + 1) c d) 0 ≤
          b / (a + b) * max (gap k a (b + 1) c d') 0 :=
        mul_le_mul_of_nonneg_left (max_le_max_right 0 hb1_le) (div_nonneg (le_of_lt hb) (le_of_lt hs))
      linarith
    have hq_lt : c / (c + d') < c / (c + d) := by
      rw [div_lt_div_iff₀ ht' ht]; nlinarith
    have hd_eq : d / (c + d) = 1 - c / (c + d) := by field_simp [ne_of_gt ht]; ring
    have hd'_eq : d' / (c + d') = 1 - c / (c + d') := by field_simp [ne_of_gt ht']; ring
    have hxy : min (gap k a b (c + 1) d) 0 ≤ min (gap k a b c (d + 1)) 0 :=
      min_le_min_right 0 (monotone_gap k ha hb (by linarith) hd ha hb hc (by linarith)
        le_rfl le_rfl (by linarith) (by linarith))
    have hB_le : c / (c + d) * min (gap k a b (c + 1) d) 0 +
        d / (c + d) * min (gap k a b c (d + 1)) 0 ≤
        c / (c + d') * min (gap k a b (c + 1) d') 0 +
        d' / (c + d') * min (gap k a b c (d' + 1)) 0 := by
      rw [hd_eq, hd'_eq]
      have h1 : min (gap k a b (c + 1) d) 0 ≤ min (gap k a b (c + 1) d') 0 :=
        min_le_min_right 0 (le_of_lt hc1_lt)
      have h2 : min (gap k a b c (d + 1)) 0 ≤ min (gap k a b c (d' + 1)) 0 :=
        min_le_min_right 0 hd1_le
      have hq'0 : 0 ≤ c / (c + d') := div_nonneg (le_of_lt hc) (le_of_lt ht')
      have h1q : 0 ≤ 1 - c / (c + d) := by rw [← hd_eq]; exact div_nonneg (le_of_lt hd) (le_of_lt ht)
      nlinarith
    have hchain : gap k a b (c + 1) d < gap k (a + 1) b c d' := by
      have h1 : gap k a b (c + 1) d ≤ gap k a b c d :=
        monotone_gap k ha hb (by linarith) hd ha hb hc hd le_rfl le_rfl (by linarith) le_rfl
      have h2 : gap k a b c d < gap k a b c d' := strict_mono_d k ha hb hc hd hdd'
      have h3 : gap k a b c d' ≤ gap k (a + 1) b c d' :=
        monotone_gap k ha hb hc hd' (by linarith) hb hc hd' (by linarith) le_rfl le_rfl le_rfl
      linarith
    rcases lt_or_ge 0 (gap k (a + 1) b c d') with hpos | hnonpos
    · have hmax_lt : max (gap k (a + 1) b c d) 0 < max (gap k (a + 1) b c d') 0 := by
        rw [max_eq_left (le_of_lt hpos)]
        exact max_lt ha1_lt hpos
      have hA_lt : a / (a + b) * max (gap k (a + 1) b c d) 0 +
          b / (a + b) * max (gap k a (b + 1) c d) 0 <
          a / (a + b) * max (gap k (a + 1) b c d') 0 +
          b / (a + b) * max (gap k a (b + 1) c d') 0 := by
        have m1 : a / (a + b) * max (gap k (a + 1) b c d) 0 <
            a / (a + b) * max (gap k (a + 1) b c d') 0 :=
          mul_lt_mul_of_pos_left hmax_lt (div_pos ha hs)
        have m2 : b / (a + b) * max (gap k a (b + 1) c d) 0 ≤
            b / (a + b) * max (gap k a (b + 1) c d') 0 :=
          mul_le_mul_of_nonneg_left (max_le_max_right 0 hb1_le) (div_nonneg (le_of_lt hb) (le_of_lt hs))
        linarith
      linarith
    · have hneg : gap k a b (c + 1) d < 0 := by linarith
      have hmin_lt : min (gap k a b (c + 1) d) 0 < min (gap k a b (c + 1) d') 0 := by
        rw [min_eq_left (le_of_lt hneg)]
        exact lt_min hc1_lt hneg
      have hB_lt : c / (c + d) * min (gap k a b (c + 1) d) 0 +
          d / (c + d) * min (gap k a b c (d + 1)) 0 <
          c / (c + d') * min (gap k a b (c + 1) d') 0 +
          d' / (c + d') * min (gap k a b c (d' + 1)) 0 := by
        rw [hd_eq, hd'_eq]
        have h2 : min (gap k a b c (d + 1)) 0 ≤ min (gap k a b c (d' + 1)) 0 :=
          min_le_min_right 0 hd1_le
        have hq'pos : 0 < c / (c + d') := div_pos hc ht'
        have h1q : 0 ≤ 1 - c / (c + d) := by rw [← hd_eq]; exact div_nonneg (le_of_lt hd) (le_of_lt ht)
        nlinarith
      linarith

private lemma succ_nonneg_of_nonneg (k : ℕ) {x b c d : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 ≤ gap (k + 1) x b c d) :
    0 ≤ gap k (x + 1) b c d := by
  by_contra hlt
  push Not at hlt
  have hs : 0 < x + b := by linarith
  have ht : 0 < c + d := by linarith
  rw [exchange k hs ht] at hg
  have hxm : gap k x (b + 1) c d < 0 :=
    lt_of_le_of_lt (monotone_gap k hx (by linarith) hc hd (by linarith) hb hc hd
      (by linarith) (by linarith) le_rfl le_rfl) hlt
  have hcp : gap k x b (c + 1) d < 0 :=
    lt_of_le_of_lt (monotone_gap k hx hb (by linarith) hd (by linarith) hb hc hd
      (by linarith) le_rfl (by linarith) le_rfl) hlt
  rw [max_eq_right (le_of_lt hlt), max_eq_right (le_of_lt hxm),
      min_eq_left (le_of_lt hcp)] at hg
  have h1 : c / (c + d) * gap k x b (c + 1) d < 0 :=
    mul_neg_of_pos_of_neg (div_pos hc ht) hcp
  have h2 : d / (c + d) * min (gap k x b c (d + 1)) 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hd) (le_of_lt ht)) (min_le_right _ _)
  linarith

private lemma lemma3_step (k : ℕ) {x b c d : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 ≤ gap (k + 1) x b c d) :
    (x + 1) / (x + b + 1) * (gap k (x + 2) b c d - gap k (x + 1) b c d) ≤
      gap (k + 1) (x + 1) b c d - gap (k + 1) x b c d := by
  have hs : 0 < x + b := by linarith
  have hs1 : 0 < x + 1 + b := by linarith
  have ht : 0 < c + d := by linarith
  have hsucc : 0 ≤ gap k (x + 1) b c d := succ_nonneg_of_nonneg k hx hb hc hd hg
  have hsucc2 : 0 ≤ gap k (x + 2) b c d :=
    le_trans hsucc (monotone_gap k (by linarith) hb hc hd (by linarith) hb hc hd
      (by linarith) le_rfl le_rfl le_rfl)
  rw [exchange k hs1 ht, exchange k hs ht]
  have hB1 : c / (c + d) * min (gap k x b (c + 1) d) 0 ≤
      c / (c + d) * min (gap k (x + 1) b (c + 1) d) 0 :=
    mul_le_mul_of_nonneg_left
      (min_le_min_right 0 (monotone_gap k hx hb (by linarith) hd (by linarith) hb (by linarith) hd
        (by linarith) le_rfl le_rfl le_rfl))
      (div_nonneg (le_of_lt hc) (le_of_lt ht))
  have hB2 : d / (c + d) * min (gap k x b c (d + 1)) 0 ≤
      d / (c + d) * min (gap k (x + 1) b c (d + 1)) 0 :=
    mul_le_mul_of_nonneg_left
      (min_le_min_right 0 (monotone_gap k hx hb hc (by linarith) (by linarith) hb hc (by linarith)
        (by linarith) le_rfl le_rfl le_rfl))
      (div_nonneg (le_of_lt hd) (le_of_lt ht))
  have hr_le : x / (x + b) ≤ (x + 1) / (x + 1 + b) := by
    rw [div_le_div_iff₀ hs hs1]; nlinarith
  have h1r : b / (x + b) = 1 - x / (x + b) := by field_simp [ne_of_gt hs]; ring
  have h1r1 : b / (x + 1 + b) = 1 - (x + 1) / (x + 1 + b) := by field_simp [ne_of_gt hs1]; ring
  have h_ord : max (gap k x (b + 1) c d) 0 ≤ max (gap k (x + 1) b c d) 0 :=
    max_le_max_right 0 (monotone_gap k hx (by linarith) hc hd (by linarith) hb hc hd
      (by linarith) (by linarith) le_rfl le_rfl)
  have h_fail : max (gap k x (b + 1) c d) 0 ≤ max (gap k (x + 1) (b + 1) c d) 0 :=
    max_le_max_right 0 (monotone_gap k hx (by linarith) hc hd (by linarith) (by linarith) hc hd
      (by linarith) le_rfl le_rfl le_rfl)
  have h1r1_nonneg : 0 ≤ b / (x + 1 + b) := div_nonneg (le_of_lt hb) (le_of_lt hs1)
  have h_sum1 : x + 1 + 1 = x + 2 := by ring
  have h_sum2 : x + 1 + b = x + b + 1 := by ring
  rw [h_sum1, max_eq_left hsucc2, max_eq_left hsucc]
  rw [max_eq_left hsucc] at h_ord
  rw [h1r, h1r1] at *
  rw [h_sum2] at hr_le h1r1_nonneg ⊢
  nlinarith

private lemma lemma3_iter : ∀ (k : ℕ) {x b c d : ℝ},
    0 < x → 0 < b → 0 < c → 0 < d →
    0 ≤ gap k x b c d →
    (∏ j ∈ Finset.range k, (x + 1 + (j : ℝ)) / (x + b + 1 + (j : ℝ))) *
      (b / ((x + b + (k : ℝ)) * (x + b + (k : ℝ) + 1))) ≤
      gap k (x + 1) b c d - gap k x b c d
  | 0, x, b, c, d, hx, hb, _, _, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero, add_zero, gap_zero]
    have hs : x + b ≠ 0 := by linarith
    have hs1 : x + 1 + b ≠ 0 := by linarith
    have hs1' : x + b + 1 ≠ 0 := by linarith
    have h_eq : (x + 1) / (x + 1 + b) - x / (x + b) = b / ((x + b) * (x + b + 1)) := by
      field_simp [hs, hs1, hs1']; ring
    linarith
  | k + 1, x, b, c, d, hx, hb, hc, hd, hg => by
    have hstep := lemma3_step k hx hb hc hd hg
    have hsucc : 0 ≤ gap k (x + 1) b c d := succ_nonneg_of_nonneg k hx hb hc hd hg
    have hih := lemma3_iter k (x := x + 1) (by linarith) hb hc hd hsucc
    have hpos : 0 ≤ (x + 1) / (x + b + 1) := div_nonneg (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hih hpos
    have h_eq1 : x + 1 + 1 = x + 2 := by ring
    rw [h_eq1] at hmul
    have hprod :
        (x + 1) / (x + b + 1) *
          ((∏ j ∈ Finset.range k, (x + 1 + 1 + (j : ℝ)) / (x + 1 + b + 1 + (j : ℝ))) *
            (b / ((x + 1 + b + (k : ℝ)) * (x + 1 + b + (k : ℝ) + 1)))) =
        (∏ j ∈ Finset.range (k + 1), (x + 1 + (j : ℝ)) / (x + b + 1 + (j : ℝ))) *
          (b / ((x + b + ((k + 1 : ℕ) : ℝ)) * (x + b + ((k + 1 : ℕ) : ℝ) + 1))) := by
      rw [Finset.prod_range_succ']
      push_cast
      have h0 : (x + 1 + 0) / (x + b + 1 + 0) = (x + 1) / (x + b + 1) := by ring
      rw [h0]
      have hcongr : (∏ j ∈ Finset.range k, (x + 1 + 1 + (j : ℝ)) / (x + 1 + b + 1 + (j : ℝ))) =
          (∏ j ∈ Finset.range k, (x + 1 + ((j : ℝ) + 1)) / (x + b + 1 + ((j : ℝ) + 1))) := by
        apply Finset.prod_congr rfl
        intro j _
        ring_nf
      rw [hcongr]
      have hden : (x + 1 + b + (k : ℝ)) * (x + 1 + b + (k : ℝ) + 1) =
          (x + b + ((k : ℝ) + 1)) * (x + b + ((k : ℝ) + 1) + 1) := by ring
      rw [hden]
      ring
    rw [h_eq1] at hprod
    linarith

private lemma lipschitz_shift : ∀ (l : ℕ) {a b c d h : ℝ},
    0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ h → h < d →
    0 ≤ value l a b (c + h) (d - h) - value l a b c d ∧
      value l a b (c + h) (d - h) - value l a b c d ≤ (l : ℝ) * h / (c + d)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [value]
  | l + 1, a, b, c, d, h, ha, hb, hc, hd, hh, hhd => by
    have hs : 0 < a + b := by linarith
    have ht : 0 < c + d := by linarith
    have ht1 : 0 < c + d + 1 := by linarith
    have hch : c + h + (d - h) = c + d := by ring
    -- First arm bounds
    have hf1 := lipschitz_shift l (a := a + 1) (b := b) (c := c) (d := d) (h := h)
      (by linarith) hb hc hd hh hhd
    have hf2 := lipschitz_shift l (a := a) (b := b + 1) (c := c) (d := d) (h := h)
      ha (by linarith) hc hd hh hhd
    have hpf_diff :
        pullFirst l a b (c + h) (d - h) - pullFirst l a b c d =
        a / (a + b) * (value l (a + 1) b (c + h) (d - h) - value l (a + 1) b c d) +
        b / (a + b) * (value l a (b + 1) (c + h) (d - h) - value l a (b + 1) c d) := by
      simp only [pullFirst]; ring
    have hpf_ge : 0 ≤ pullFirst l a b (c + h) (d - h) - pullFirst l a b c d := by
      rw [hpf_diff]
      exact add_nonneg
        (mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hs)) hf1.1)
        (mul_nonneg (div_nonneg (le_of_lt hb) (le_of_lt hs)) hf2.1)
    have hpf_le : pullFirst l a b (c + h) (d - h) - pullFirst l a b c d ≤
        ((l + 1 : ℕ) : ℝ) * h / (c + d) := by
      rw [hpf_diff]
      have h1 : a / (a + b) * (value l (a + 1) b (c + h) (d - h) - value l (a + 1) b c d) ≤
          a / (a + b) * ((l : ℝ) * h / (c + d)) :=
        mul_le_mul_of_nonneg_left hf1.2 (div_nonneg (le_of_lt ha) (le_of_lt hs))
      have h2 : b / (a + b) * (value l a (b + 1) (c + h) (d - h) - value l a (b + 1) c d) ≤
          b / (a + b) * ((l : ℝ) * h / (c + d)) :=
        mul_le_mul_of_nonneg_left hf2.2 (div_nonneg (le_of_lt hb) (le_of_lt hs))
      have hsum : a / (a + b) * ((l : ℝ) * h / (c + d)) +
          b / (a + b) * ((l : ℝ) * h / (c + d)) = (l : ℝ) * h / (c + d) := by
        field_simp [ne_of_gt hs, ne_of_gt ht]
      have hstep : (l : ℝ) * h / (c + d) ≤ ((l + 1 : ℕ) : ℝ) * h / (c + d) := by
        push_cast
        have : 0 ≤ h / (c + d) := div_nonneg hh (le_of_lt ht)
        have : ((l : ℝ) + 1) * h / (c + d) = (l : ℝ) * h / (c + d) + h / (c + d) := by ring
        linarith
      linarith
    -- Second arm bounds
    have hs1 := lipschitz_shift l (a := a) (b := b) (c := c + 1) (d := d) (h := h)
      ha hb (by linarith) hd hh hhd
    have hs2 := lipschitz_shift l (a := a) (b := b) (c := c) (d := d + 1) (h := h)
      ha hb hc (by linarith) hh (by linarith)
    have hunit := lipschitz_shift l (a := a) (b := b) (c := c) (d := d + 1) (h := 1)
      ha hb hc (by linarith) zero_le_one (by linarith)
    have hunit_simp : value l a b (c + 1) d - value l a b c (d + 1) =
        value l a b (c + 1) (d + 1 - 1) - value l a b c (d + 1) := by
      ring_nf
    have hps_diff :
        pullSecond l a b (c + h) (d - h) - pullSecond l a b c d =
        (c + h) / (c + d) * (value l a b (c + 1 + h) (d - h) - value l a b (c + 1) d) +
        (d - h) / (c + d) * (value l a b (c + h) (d + 1 - h) - value l a b c (d + 1)) +
        h / (c + d) * (1 + (value l a b (c + 1) d - value l a b c (d + 1))) := by
      simp only [pullSecond, hch]
      have h1 : c + h + 1 = c + 1 + h := by ring
      have h2 : d - h + 1 = d + 1 - h := by ring
      rw [h1, h2]
      field_simp [ne_of_gt ht]
      ring
    have hps_ge : 0 ≤ pullSecond l a b (c + h) (d - h) - pullSecond l a b c d := by
      rw [hps_diff]
      have t1 : 0 ≤ (c + h) / (c + d) * (value l a b (c + 1 + h) (d - h) - value l a b (c + 1) d) :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt ht)) hs1.1
      have t2 : 0 ≤ (d - h) / (c + d) * (value l a b (c + h) (d + 1 - h) - value l a b c (d + 1)) :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt ht)) hs2.1
      have t3 : 0 ≤ h / (c + d) * (1 + (value l a b (c + 1) d - value l a b c (d + 1))) := by
        rw [hunit_simp]
        exact mul_nonneg (div_nonneg hh (le_of_lt ht)) (by linarith [hunit.1])
      linarith
    have hps_le : pullSecond l a b (c + h) (d - h) - pullSecond l a b c d ≤
        ((l + 1 : ℕ) : ℝ) * h / (c + d) := by
      rw [hps_diff]
      have hc1d : c + 1 + d = c + d + 1 := by ring
      have hcd1 : c + (d + 1) = c + d + 1 := by ring
      have t1 : (c + h) / (c + d) * (value l a b (c + 1 + h) (d - h) - value l a b (c + 1) d) ≤
          (c + h) / (c + d) * ((l : ℝ) * h / (c + d + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (le_of_lt ht))
        rw [← hc1d]; exact hs1.2
      have t2 : (d - h) / (c + d) * (value l a b (c + h) (d + 1 - h) - value l a b c (d + 1)) ≤
          (d - h) / (c + d) * ((l : ℝ) * h / (c + d + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (le_of_lt ht))
        rw [← hcd1]; exact hs2.2
      have t3 : h / (c + d) * (1 + (value l a b (c + 1) d - value l a b c (d + 1))) ≤
          h / (c + d) * (1 + (l : ℝ) / (c + d + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hh (le_of_lt ht))
        rw [hunit_simp]
        have hu2 := hunit.2
        rw [hcd1, mul_one] at hu2
        linarith
      have hcomb :
          (c + h) / (c + d) * ((l : ℝ) * h / (c + d + 1)) +
          (d - h) / (c + d) * ((l : ℝ) * h / (c + d + 1)) +
          h / (c + d) * (1 + (l : ℝ) / (c + d + 1)) =
          ((l + 1 : ℕ) : ℝ) * h / (c + d) := by
        push_cast
        field_simp [ne_of_gt ht, ne_of_gt ht1]
        ring
      linarith
    -- Combine via max
    change 0 ≤ max (pullFirst l a b (c + h) (d - h)) (pullSecond l a b (c + h) (d - h)) -
        max (pullFirst l a b c d) (pullSecond l a b c d) ∧
      max (pullFirst l a b (c + h) (d - h)) (pullSecond l a b (c + h) (d - h)) -
        max (pullFirst l a b c d) (pullSecond l a b c d) ≤ ((l + 1 : ℕ) : ℝ) * h / (c + d)
    constructor
    · have : max (pullFirst l a b c d) (pullSecond l a b c d) ≤
          max (pullFirst l a b (c + h) (d - h)) (pullSecond l a b (c + h) (d - h)) :=
        max_le_max (by linarith) (by linarith)
      linarith
    · have : max (pullFirst l a b (c + h) (d - h)) (pullSecond l a b (c + h) (d - h)) ≤
          max (pullFirst l a b c d) (pullSecond l a b c d) + ((l + 1 : ℕ) : ℝ) * h / (c + d) := by
        apply max_le
        · linarith [le_max_left (pullFirst l a b c d) (pullSecond l a b c d)]
        · linarith [le_max_right (pullFirst l a b c d) (pullSecond l a b c d)]
      linarith

private lemma gap_shift_bound (k : ℕ) {a b h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h) (hhb : h < b) :
    -gap k a b (a + h) (b - h) ≤ ((k : ℝ) + 1) * h / (a + b) := by
  have hs : 0 < a + b := by linarith
  have hs1 : 0 < a + b + 1 := by linarith
  have hdiag : gap k a b a b = 0 := gap_diag k a b
  have hf1 := lipschitz_shift k (a := a + 1) (b := b) (c := a) (d := b) (h := h)
    (by linarith) hb ha hb hh hhb
  have hf2 := lipschitz_shift k (a := a) (b := b + 1) (c := a) (d := b) (h := h)
    ha (by linarith) ha hb hh hhb
  have hpf_ge : pullFirst k a b a b ≤ pullFirst k a b (a + h) (b - h) := by
    have : pullFirst k a b (a + h) (b - h) - pullFirst k a b a b =
        a / (a + b) * (value k (a + 1) b (a + h) (b - h) - value k (a + 1) b a b) +
        b / (a + b) * (value k a (b + 1) (a + h) (b - h) - value k a (b + 1) a b) := by
      simp only [pullFirst]; ring
    have hnonneg : 0 ≤ pullFirst k a b (a + h) (b - h) - pullFirst k a b a b := by
      rw [this]
      exact add_nonneg
        (mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hs)) hf1.1)
        (mul_nonneg (div_nonneg (le_of_lt hb) (le_of_lt hs)) hf2.1)
    linarith
  have hs1' := lipschitz_shift k (a := a) (b := b) (c := a + 1) (d := b) (h := h)
    ha hb (by linarith) hb hh hhb
  have hs2' := lipschitz_shift k (a := a) (b := b) (c := a) (d := b + 1) (h := h)
    ha hb ha (by linarith) hh (by linarith)
  have hunit := lipschitz_shift k (a := a) (b := b) (c := a) (d := b + 1) (h := 1)
    ha hb ha (by linarith) zero_le_one (by linarith)
  have hps_le : pullSecond k a b (a + h) (b - h) - pullSecond k a b a b ≤
      ((k : ℝ) + 1) * h / (a + b) := by
    have hah : a + h + (b - h) = a + b := by ring
    have hps_diff :
        pullSecond k a b (a + h) (b - h) - pullSecond k a b a b =
        (a + h) / (a + b) * (value k a b (a + 1 + h) (b - h) - value k a b (a + 1) b) +
        (b - h) / (a + b) * (value k a b (a + h) (b + 1 - h) - value k a b a (b + 1)) +
        h / (a + b) * (1 + (value k a b (a + 1) b - value k a b a (b + 1))) := by
      simp only [pullSecond, hah]
      have h1 : a + h + 1 = a + 1 + h := by ring
      have h2 : b - h + 1 = b + 1 - h := by ring
      rw [h1, h2]
      field_simp [ne_of_gt hs]
      ring
    rw [hps_diff]
    have ha1b : a + 1 + b = a + b + 1 := by ring
    have hab1 : a + (b + 1) = a + b + 1 := by ring
    have t1 : (a + h) / (a + b) * (value k a b (a + 1 + h) (b - h) - value k a b (a + 1) b) ≤
        (a + h) / (a + b) * ((k : ℝ) * h / (a + b + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (le_of_lt hs))
      rw [← ha1b]; exact hs1'.2
    have t2 : (b - h) / (a + b) * (value k a b (a + h) (b + 1 - h) - value k a b a (b + 1)) ≤
        (b - h) / (a + b) * ((k : ℝ) * h / (a + b + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (le_of_lt hs))
      rw [← hab1]; exact hs2'.2
    have t3 : h / (a + b) * (1 + (value k a b (a + 1) b - value k a b a (b + 1))) ≤
        h / (a + b) * (1 + (k : ℝ) / (a + b + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hh (le_of_lt hs))
      have hunit_simp : value k a b (a + 1) b - value k a b a (b + 1) =
          value k a b (a + 1) (b + 1 - 1) - value k a b a (b + 1) := by ring_nf
      rw [hunit_simp]
      have hu2 := hunit.2
      rw [hab1, mul_one] at hu2
      linarith
    have hcomb :
        (a + h) / (a + b) * ((k : ℝ) * h / (a + b + 1)) +
        (b - h) / (a + b) * ((k : ℝ) * h / (a + b + 1)) +
        h / (a + b) * (1 + (k : ℝ) / (a + b + 1)) =
        ((k : ℝ) + 1) * h / (a + b) := by
      field_simp [ne_of_gt hs, ne_of_gt hs1]
      ring
    linarith
  have hg_diff : -gap k a b (a + h) (b - h) =
      (pullFirst k a b a b - pullFirst k a b (a + h) (b - h)) +
      (pullSecond k a b (a + h) (b - h) - pullSecond k a b a b) := by
    have : gap k a b a b = pullFirst k a b a b - pullSecond k a b a b := rfl
    have : gap k a b (a + h) (b - h) = pullFirst k a b (a + h) (b - h) - pullSecond k a b (a + h) (b - h) := rfl
    linarith
  linarith

private theorem prove_H2 :
    OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n p s c d hn hp hp1 hs hc hd hpq hst
  dsimp only
  intro hclose htie hneg
  set S := s + 1
  set a := p * S
  set b := (1 - p) * S
  have hS : 1 < S := by simp only [S]; linarith
  have hS0 : 0 < S := by linarith
  have ha : 0 < a := mul_pos hp hS0
  have hb : 0 < b := mul_pos (by linarith) hS0
  have hab : a + b = S := by simp only [a, b]; ring
  set Cn := p * (1 - p) / (S * (s + 2)) *
    (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) *
    (b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2)))
  change gap (n + 1) a b c d = 0 at htie
  -- Step 1: c ≥ a
  have hca : a ≤ c := by
    have hcd : 0 < c + d := by linarith
    have h1 : p * (c + d) ≤ c := by
      have := (le_div_iff₀ hcd).mp hpq
      linarith
    have h2 : p * S ≤ p * (c + d) := mul_le_mul_of_nonneg_left hst (le_of_lt hp)
    linarith
  -- Step 2: d ≥ b (by strict monotonicity in d and symmetry)
  have hdb : b ≤ d := by
    by_contra hlt
    push Not at hlt
    have h1 : gap (n + 1) a b c d ≤ gap (n + 1) a b a d :=
      monotone_gap (n + 1) ha hb hc hd ha hb ha hd le_rfl le_rfl hca le_rfl
    have h2 : gap (n + 1) a b a d < gap (n + 1) a b a b :=
      strict_mono_d (n + 1) ha hb ha hd hlt
    have h3 : gap (n + 1) a b a b = 0 := gap_diag (n + 1) a b
    linarith
  -- Step 3: h = c - a satisfies 0 ≤ h ≤ (c + d) - S and h < b
  set h := c - a
  have hh0 : 0 ≤ h := by linarith
  have hh_le_TS : h ≤ (c + d) - S := by linarith
  have hprod_le_one : (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) ≤ 1 := by
    apply Finset.prod_le_one
    · intro j _
      exact div_nonneg (by positivity) (by positivity)
    · intro j _
      rw [div_le_one (by positivity)]
      linarith
  have hprod_nonneg : 0 ≤ (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) :=
    Finset.prod_nonneg fun j _ => div_nonneg (by positivity) (by positivity)
  have hCn_lt : S * Cn / ((n : ℝ) + 3) < b := by
    have hn0 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hfac1 : p * (1 - p) / (S * (s + 2)) * S < 1 := by
      have : p * (1 - p) / (S * (s + 2)) * S = p * (1 - p) / (s + 2) := by
        field_simp [ne_of_gt hS0, show s + 2 ≠ 0 by linarith]
      rw [this, div_lt_one (by linarith)]
      nlinarith
    have hfac2 : b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2)) < b := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (S + (n : ℝ) + 1) * (S + (n : ℝ) + 2) := by nlinarith
      nlinarith
    have hSCn : S * Cn < b := by
      have hEq : S * Cn = (p * (1 - p) / (S * (s + 2)) * S) *
          (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) *
          (b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2))) := by
        simp only [Cn]; ring
      rw [hEq]
      have h1 : (p * (1 - p) / (S * (s + 2)) * S) *
          (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) ≤ 1 := by
        have hnn : 0 ≤ p * (1 - p) / (S * (s + 2)) * S := by positivity
        nlinarith
      have h2 : 0 < b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2)) := by positivity
      nlinarith
    have : S * Cn / ((n : ℝ) + 3) < b / 1 := by
      rw [div_one]
      have : S * Cn / ((n : ℝ) + 3) ≤ S * Cn := by
        rw [div_le_iff₀ hn0]
        have hCn_nn : 0 ≤ Cn := by
          simp only [Cn]
          exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (le_of_lt hp) (by linarith)) (by positivity)) hprod_nonneg) (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hSCn_nn : 0 ≤ S * Cn := mul_nonneg (le_of_lt hS0) hCn_nn
        nlinarith
      linarith
    linarith
  have hhb : h < b := by
    have : h ≤ S * Cn / ((n : ℝ) + 3) := le_trans hh_le_TS hclose
    linarith
  -- Step 4: Lipschitz bound gives -g_{n+2}(a,b,c,d) ≤ Cn
  have hgap_mono : gap (n + 2) a b (a + h) (b - h) ≤ gap (n + 2) a b c d := by
    have hch : a + h = c := by simp only [h]; ring
    have hbd : b - h ≤ d := by linarith
    rw [hch]
    exact monotone_gap (n + 2) ha hb hc (by linarith) ha hb hc hd le_rfl le_rfl le_rfl hbd
  have hlip : -gap (n + 2) a b (a + h) (b - h) ≤ ((n : ℝ) + 3) * h / S := by
    have := gap_shift_bound (n + 2) ha hb hh0 hhb
    rw [hab] at this
    push_cast at this
    have h3 : ((n : ℝ) + 2 + 1) * h / S = ((n : ℝ) + 3) * h / S := by ring
    linarith
  have hlip_Cn : ((n : ℝ) + 3) * h / S ≤ Cn := by
    have h1 : h ≤ S * Cn / ((n : ℝ) + 3) := le_trans hh_le_TS hclose
    have hn3 : 0 < (n : ℝ) + 3 := by positivity
    rw [div_le_iff₀ hS0]
    have := (le_div_iff₀ hn3).mp h1
    linarith
  -- Step 5: Lemma 3 gives Cn ≤ Mn
  have hgn_nn : 0 ≤ gap n (a + 1) b c d :=
    succ_nonneg_of_nonneg n ha hb hc hd (by linarith)
  have hlem3 := lemma3_iter n (x := a + 1) (by linarith) hb hc hd hgn_nn
  have hDn : gap n (a + 2) b c d - gap n (a + 1) b c d ≤
      max (gap n (a + 2) b c d) 0 - max (gap n (a + 1) (b + 1) c d) 0 := by
    have h1 : gap n (a + 2) b c d ≤ max (gap n (a + 2) b c d) 0 := le_max_left _ _
    have h2 : max (gap n (a + 1) (b + 1) c d) 0 ≤ gap n (a + 1) b c d := by
      apply max_le _ hgn_nn
      exact monotone_gap n (by linarith) (by linarith) hc hd (by linarith) hb hc hd
        le_rfl (by linarith) le_rfl le_rfl
    linarith
  have hCn_le_Mn : Cn ≤ p * (1 - p) / (S * (s + 2)) *
      (max (gap n (a + 2) b c d) 0 - max (gap n (a + 1) (b + 1) c d) 0) := by
    have hpref_nn : 0 ≤ p * (1 - p) / (S * (s + 2)) :=
      div_nonneg (mul_nonneg (le_of_lt hp) (by linarith)) (by positivity)
    have hlem3' :
        (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) *
          (b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2))) ≤
        gap n (a + 2) b c d - gap n (a + 1) b c d := by
      have ha11 : a + 1 + 1 = a + 2 := by ring
      have ha1b : a + 1 + b = S + 1 := by linarith
      rw [ha11] at hlem3
      have hcongr : (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (a + 1 + b + 1 + (j : ℝ))) =
          (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) := by
        apply Finset.prod_congr rfl
        intro j _
        have : a + 1 + b + 1 + (j : ℝ) = S + 2 + (j : ℝ) := by linarith
        rw [this]
      rw [hcongr] at hlem3
      have hden : (a + 1 + b + (n : ℝ)) * (a + 1 + b + (n : ℝ) + 1) =
          (S + (n : ℝ) + 1) * (S + (n : ℝ) + 2) := by linarith
      rw [hden] at hlem3
      exact hlem3
    have hmul := mul_le_mul_of_nonneg_left (le_trans hlem3' hDn) hpref_nn
    have hCn_eq : Cn = p * (1 - p) / (S * (s + 2)) *
        ((∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / (S + 2 + (j : ℝ))) *
          (b / ((S + (n : ℝ) + 1) * (S + (n : ℝ) + 2)))) := by
      simp only [Cn]; ring
    linarith
  change -gap (n + 2) a b c d ≤ p * (1 - p) / ((s + 1) * (s + 2)) *
    (max (gap n (a + 2) b c d) 0 - max (gap n (a + 1) (b + 1) c d) 0)
  linarith

end OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H2.prove_H2
