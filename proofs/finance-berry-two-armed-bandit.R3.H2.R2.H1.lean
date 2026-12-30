import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2

-- Step finance-berry-two-armed-bandit.R3.H2.R2.H1: hypothesis H1 of reduction finance-berry-two-armed-bandit.R3.H2.R2
-- Credit: @csjune

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3
  (swap_value exchange swap_gap avg_le monotone_gap)

namespace BerryRunProof

private noncomputable def R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ _ => 1
  | N + 1 => fun a b c d =>
      a / (a + b) * R N (a + 1) b c d +
        (1 - a / (a + b)) * max (R N a (b + 1) c d - R N c d a (b + 1)) 0

private noncomputable def W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ _ => 0
  | N + 1 => fun a b c d =>
      a / (a + b) * (1 + W N (a + 1) b c d) +
        b / (a + b) * value N a (b + 1) c d

private noncomputable def S (N : ℕ) (a b c d : ℝ) : ℝ :=
  W N a b c d - R N a b c d

private lemma one_sub_div_add {a b : ℝ} (hab : a + b ≠ 0) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp [hab]
  ring

private lemma R_nonneg_and_mono (N : ℕ) :
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R N a b c d) ∧
    (∀ a b c d a' b' c' d' : ℝ,
      0 < a → 0 < b' → 0 < c' → 0 < d →
      a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' →
      R N a b c d ≤ R N a' b' c' d') := by
  induction N with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ _ _ => by simp [R], fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [R]⟩
  | succ N ih =>
    have hmax_le : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
        max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤ R N (a + 1) b c d := by
      intro a b c d ha hb hc hd
      refine max_le ?_ (ih.1 (a + 1) b c d (by linarith) hb hc hd)
      have hnn := ih.1 c d a (b + 1) hc hd ha (by linarith)
      have hle := ih.2 a (b + 1) c d (a + 1) b c d ha hb hc hd
        (by linarith) (by linarith) le_rfl le_rfl
      linarith
    refine ⟨?_, ?_⟩
    · intro a b c d ha hb hc hd
      have hab : a + b ≠ 0 := by linarith
      unfold R
      rw [one_sub_div_add hab]
      exact add_nonneg
        (mul_nonneg (div_nonneg ha.le (by linarith)) (ih.1 (a + 1) b c d (by linarith) hb hc hd))
        (mul_nonneg (div_nonneg hb.le (by linarith)) (le_max_right _ _))
    · intro a b c d a' b' c' d' ha hb' hc' hd haa hbb hcc hdd
      have ha' : 0 < a' := lt_of_lt_of_le ha haa
      have hb : 0 < b := lt_of_lt_of_le hb' hbb
      have hc : 0 < c := lt_of_lt_of_le hc' hcc
      have hd' : 0 < d' := lt_of_lt_of_le hd hdd
      have hp0 : 0 ≤ a / (a + b) := div_nonneg ha.le (by linarith)
      have hp1 : a / (a + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hpq : a / (a + b) ≤ a' / (a' + b') := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [mul_le_mul_of_nonneg_left hbb ha.le,
          mul_le_mul_of_nonneg_right haa hb.le]
      have hx : R N (a + 1) b c d ≤ R N (a' + 1) b' c' d' :=
        ih.2 (a + 1) b c d (a' + 1) b' c' d' (by linarith) hb' hc' hd
          (by linarith) hbb hcc hdd
      have hy : max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤
          max (R N a' (b' + 1) c' d' - R N c' d' a' (b' + 1)) 0 := by
        refine max_le_max (sub_le_sub ?_ ?_) le_rfl
        · exact ih.2 a (b + 1) c d a' (b' + 1) c' d' ha (by linarith) hc' hd
            haa (by linarith) hcc hdd
        · exact ih.2 c' d' a' (b' + 1) c d a (b + 1) hc' hd ha (by linarith)
            hcc hdd haa (by linarith)
      have hvu := hmax_le a' b' c' d' ha' hb' hc' hd'
      exact avg_le hp0 hp1 hpq hx hy hvu

private lemma R_max_le (N : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤ R N (a + 1) b c d := by
  have h := R_nonneg_and_mono N
  refine max_le ?_ (h.1 (a + 1) b c d (by linarith) hb hc hd)
  have hnn := h.1 c d a (b + 1) hc hd ha (by linarith)
  have hle := h.2 a (b + 1) c d (a + 1) b c d ha hb hc hd
    (by linarith) (by linarith) le_rfl le_rfl
  linarith

private lemma monotone_gap_full (n : ℕ) {a b c d a' b' c' d' : ℝ}
    (ha : 0 < a) (hb' : 0 < b') (hc' : 0 < c') (hd : 0 < d)
    (haa : a ≤ a') (hbb : b' ≤ b) (hcc : c' ≤ c) (hdd : d ≤ d') :
    pullFirst n a b c d - pullSecond n a b c d ≤
      pullFirst n a' b' c' d' - pullSecond n a' b' c' d' := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hc : 0 < c := lt_of_lt_of_le hc' hcc
  have h1 := monotone_gap n a b a' b' c d ha hb' hc hd haa hbb
  have h2 := monotone_gap n c' d' c d a' b' hc' hd ha' hb' hcc hdd
  have hs1 := swap_gap n a' b' c d
  have hs2 := swap_gap n a' b' c' d'
  linarith

private lemma stay_on_winner (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond (n + 1) a b c d ≤ pullFirst (n + 1) a b c d) :
    pullSecond n (a + 1) b c d ≤ pullFirst n (a + 1) b c d := by
  by_contra hnot
  have hlt : pullFirst n (a + 1) b c d < pullSecond n (a + 1) b c d := lt_of_not_ge hnot
  have hg1 : pullFirst n (a + 1) b c d - pullSecond n (a + 1) b c d < 0 := sub_neg.mpr hlt
  have hg2 : pullFirst n a (b + 1) c d - pullSecond n a (b + 1) c d < 0 :=
    lt_of_le_of_lt
      (monotone_gap_full n ha hb hc hd (by linarith) (by linarith) le_rfl le_rfl) hg1
  have hg3 : pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d < 0 :=
    lt_of_le_of_lt
      (monotone_gap_full n ha hb hc hd (by linarith) le_rfl (by linarith) le_rfl) hg1
  have hex := exchange n a b c d (by linarith) (by linarith)
  dsimp only at hex
  rw [max_eq_right hg1.le, max_eq_right hg2.le] at hex
  have hpos1 : 0 < c / (c + d) * max (-(pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d)) 0 :=
    mul_pos (div_pos hc (by linarith)) (lt_max_of_lt_left (neg_pos.mpr hg3))
  have hnn2 : 0 ≤ d / (c + d) * max (-(pullFirst n a b c (d + 1) - pullSecond n a b c (d + 1))) 0 :=
    mul_nonneg (div_nonneg hd.le (by linarith)) (le_max_right _ _)
  linarith

private lemma pullFirst_swap (n : ℕ) (a b c d : ℝ) :
    pullFirst n c d a b = pullSecond n a b c d := by
  unfold pullFirst pullSecond
  rw [swap_value n (c + 1) d a b, swap_value n c (d + 1) a b]

private lemma W_le_value (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    W n a b c d ≤ value n a b c d := by
  induction n generalizing a b c d with
  | zero =>
    simp [W, value]
  | succ n ih =>
    have hstep : W (n + 1) a b c d ≤ pullFirst n a b c d := by
      unfold W pullFirst
      have h1 := ih (by linarith : 0 < a + 1) hb hc hd
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_left h1 1)
        (div_nonneg ha.le (by linarith : 0 ≤ a + b))
      linarith
    exact hstep.trans (le_max_left (pullFirst n a b c d) (pullSecond n a b c d))

private lemma W_le_pullFirst (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    W (n + 1) a b c d ≤ pullFirst n a b c d := by
  unfold W pullFirst
  have h1 := W_le_value n (by linarith : 0 < a + 1) hb hc hd
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left h1 1)
    (div_nonneg ha.le (by linarith : 0 ≤ a + b))
  linarith

private lemma W_eq_pullFirst_of_le (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond n a b c d ≤ pullFirst n a b c d) :
    W (n + 1) a b c d = pullFirst n a b c d := by
  induction n generalizing a b c d with
  | zero =>
    simp [W, pullFirst, value]
  | succ n ih =>
    have hstay := stay_on_winner n ha hb hc hd h
    have hw := ih (by linarith) hb hc hd hstay
    have hv : value (n + 1) (a + 1) b c d = pullFirst n (a + 1) b c d :=
      max_eq_left hstay
    unfold W pullFirst
    rw [hw, hv]

private lemma value_eq_max_W (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    value n a b c d = max (W n a b c d) (W n c d a b) := by
  cases n with
  | zero =>
    simp [W, value]
  | succ n =>
    change max (pullFirst n a b c d) (pullSecond n a b c d) =
      max (W (n + 1) a b c d) (W (n + 1) c d a b)
    rcases le_total (pullSecond n a b c d) (pullFirst n a b c d) with h | h
    · have hw1 := W_eq_pullFirst_of_le n ha hb hc hd h
      have hw2 : W (n + 1) c d a b ≤ pullSecond n a b c d := by
        rw [← pullFirst_swap]
        exact W_le_pullFirst n hc hd ha hb
      rw [max_eq_left h, hw1, max_eq_left (hw2.trans h)]
    · have hsw : pullSecond n c d a b ≤ pullFirst n c d a b := by
        rw [pullFirst_swap, ← pullFirst_swap n c d a b]
        have hs := swap_gap n a b c d
        linarith
      have hw2 : W (n + 1) c d a b = pullSecond n a b c d := by
        rw [← pullFirst_swap]
        exact W_eq_pullFirst_of_le n hc hd ha hb hsw
      have hw1 := W_le_pullFirst n ha hb hc hd
      rw [max_eq_right h, hw2, max_eq_right (hw1.trans h)]

private lemma W_le_iff_pullSecond_le (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    W (n + 1) c d a b ≤ W (n + 1) a b c d ↔ pullSecond n a b c d ≤ pullFirst n a b c d := by
  constructor
  · intro h
    by_contra hnot
    have hlt : pullFirst n a b c d < pullSecond n a b c d := lt_of_not_ge hnot
    have hsw : pullSecond n c d a b ≤ pullFirst n c d a b := by
      have hs := swap_gap n a b c d
      linarith
    have hw2 : W (n + 1) c d a b = pullSecond n a b c d := by
      rw [← pullFirst_swap]
      exact W_eq_pullFirst_of_le n hc hd ha hb hsw
    have hw1 := W_le_pullFirst n ha hb hc hd
    linarith
  · intro h
    have hw1 := W_eq_pullFirst_of_le n ha hb hc hd h
    have hw2 : W (n + 1) c d a b ≤ pullSecond n a b c d := by
      rw [← pullFirst_swap]
      exact W_le_pullFirst n hc hd ha hb
    linarith

private lemma S_step (k : ℕ)
    (hSk : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S k a b c d = S k c d a b)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    S (k + 1) a b c d =
      a / (a + b) * (1 + S k (a + 1) b c d) + b / (a + b) * W k c d a (b + 1) := by
  have hv : value k a (b + 1) c d =
      W k c d a (b + 1) + max (W k a (b + 1) c d - W k c d a (b + 1)) 0 := by
    rw [value_eq_max_W k ha (by linarith) hc hd]
    rcases le_total (W k a (b + 1) c d) (W k c d a (b + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hdiff : W k a (b + 1) c d - W k c d a (b + 1) =
      R k a (b + 1) c d - R k c d a (b + 1) := by
    have h := hSk a (b + 1) c d ha (by linarith) hc hd
    unfold S at h
    linarith
  have hab : a + b ≠ 0 := by linarith
  change (a / (a + b) * (1 + W k (a + 1) b c d) + b / (a + b) * value k a (b + 1) c d) -
      (a / (a + b) * R k (a + 1) b c d +
        (1 - a / (a + b)) * max (R k a (b + 1) c d - R k c d a (b + 1)) 0) =
      a / (a + b) * (1 + (W k (a + 1) b c d - R k (a + 1) b c d)) +
        b / (a + b) * W k c d a (b + 1)
  rw [one_sub_div_add hab, hv, hdiff]
  ring

private lemma S_succ_succ_expand (m : ℕ)
    (hSm : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S m a b c d = S m c d a b)
    (hSm1 : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S (m + 1) a b c d = S (m + 1) c d a b)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    S (m + 2) a b c d =
      (a / (a + b) + c / (c + d)) +
      a / (a + b) * (c / (c + d)) * S m (a + 1) b (c + 1) d +
      a / (a + b) * (d / (c + d)) * W m (a + 1) b c (d + 1) +
      b / (a + b) * (c / (c + d)) * W m (c + 1) d a (b + 1) +
      b / (a + b) * (d / (c + d)) * value m a (b + 1) c (d + 1) := by
  rw [S_step (m + 1) hSm1 ha hb hc hd]
  rw [hSm1 (a + 1) b c d (by linarith) hb hc hd]
  rw [S_step m hSm hc hd (by linarith) hb]
  rw [hSm (c + 1) d (a + 1) b (by linarith) hd (by linarith) hb]
  change a / (a + b) * (1 + (c / (c + d) * (1 + S m (a + 1) b (c + 1) d) +
      d / (c + d) * W m (a + 1) b c (d + 1))) +
    b / (a + b) * (c / (c + d) * (1 + W m (c + 1) d a (b + 1)) +
      d / (c + d) * value m c (d + 1) a (b + 1)) = _
  rw [swap_value m c (d + 1) a (b + 1)]
  have hab : a + b ≠ 0 := by linarith
  have hcd : c + d ≠ 0 := by linarith
  field_simp [hab, hcd]
  ring

private lemma S_symm (n : ℕ) :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S n a b c d = S n c d a b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      intro a b c d _ _ _ _
      simp [S, W, R]
    | 1 =>
      intro a b c d _ _ _ _
      simp [S, W, R, value]
    | m + 2 =>
      intro a b c d ha hb hc hd
      have hSm := ih m (by omega)
      have hSm1 := ih (m + 1) (by omega)
      rw [S_succ_succ_expand m hSm hSm1 ha hb hc hd,
          S_succ_succ_expand m hSm hSm1 hc hd ha hb]
      rw [hSm (c + 1) d (a + 1) b (by linarith) hd (by linarith) hb,
          swap_value m c (d + 1) a (b + 1)]
      ring

end BerryRunProof

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R2.H1 := by
  refine ⟨BerryRunProof.R, ?_, ?_, ?_, ?_⟩
  · intro a b c d _ _ _ _
    rfl
  · intro N a b c d _ _ _ _
    rfl
  · intro N a b c d ha hb hc hd
    have hsym := BerryRunProof.S_symm (N + 1) a b c d ha hb hc hd
    unfold BerryRunProof.S at hsym
    rw [← BerryRunProof.W_le_iff_pullSecond_le N ha hb hc hd]
    constructor <;> intro h <;> linarith
  · intro N a b c d ha hb hc hd
    exact BerryRunProof.R_max_le N a b c d ha hb hc hd
