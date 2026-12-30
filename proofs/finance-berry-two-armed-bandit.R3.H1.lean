import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

namespace OMA.P_finance_berry_two_armed_bandit_R3_H1

open OMA.S_finance_berry_two_armed_bandit

private lemma martingale_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let p := a / (a + b)
    p * ((a + 1) / (a + b + 1)) + (1 - p) * (a / (a + b + 1)) = p := by
  have h1 : a + b ≠ 0 := by linarith
  have h2 : a + b + 1 ≠ 0 := by linarith
  dsimp only
  field_simp
  ring

private lemma max_le_prob_union {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    max x y ≤ x + (1 - x) * y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

private lemma value_ge_first (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (n : ℝ) * (a / (a + b)) ≤ value n a b c d := by
  induction n generalizing a b c d with
  | zero => simp [value]
  | succ n ih =>
    change (↑(n + 1) : ℝ) * (a / (a + b)) ≤ max (pullFirst n a b c d) (pullSecond n a b c d)
    refine le_trans ?_ (le_max_left _ _)
    unfold pullFirst
    have h1 := ih (a + 1) b c d (by linarith) hb
    have h2 := ih a (b + 1) c d ha (by linarith)
    have hp : 0 ≤ a / (a + b) := by positivity
    have hq : 0 ≤ b / (a + b) := by positivity
    have hstep :
        a / (a + b) * (1 + (n : ℝ) * ((a + 1) / (a + 1 + b))) +
        b / (a + b) * ((n : ℝ) * (a / (a + (b + 1)))) ≤
        a / (a + b) * (1 + value n (a + 1) b c d) +
        b / (a + b) * value n a (b + 1) c d := by
      gcongr
    refine le_trans ?_ hstep
    have hs : a + b ≠ 0 := by linarith
    have hs1 : a + b + 1 ≠ 0 := by linarith
    have ha1 : a + 1 + b = a + b + 1 := by ring
    have hb1 : a + (b + 1) = a + b + 1 := by ring
    rw [ha1, hb1, Nat.cast_succ]
    apply le_of_eq
    field_simp
    ring

private lemma value_ge_second (n : ℕ) (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (n : ℝ) * (c / (c + d)) ≤ value n a b c d := by
  rw [OMA.R_finance_berry_two_armed_bandit_R3.swap_value]
  exact value_ge_first n c d a b hc hd

private lemma value_le_upper_succ (m : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let p := a / (a + b)
    let q := c / (c + d)
    value (m + 1) a b c d ≤ max p q + (m : ℝ) * (p + (1 - p) * q) := by
  induction m generalizing a b c d with
  | zero =>
    simp [value]
  | succ m ih =>
    change max (pullFirst (m + 1) a b c d) (pullSecond (m + 1) a b c d) ≤ _
    have hs : 0 < a + b := by linarith
    have ht : 0 < c + d := by linarith
    set p := a / (a + b)
    set q := c / (c + d)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one ht).mpr (by linarith)
    have hbp : b / (a + b) = 1 - p := by
      dsimp only [p]; field_simp; ring
    have hdq : d / (c + d) = 1 - q := by
      dsimp only [q]; field_simp; ring
    apply max_le
    · -- pullFirst (m + 1)
      unfold pullFirst
      rw [hbp]
      set p1 := (a + 1) / (a + 1 + b)
      set p0 := a / (a + (b + 1))
      have hp1_0 : 0 ≤ p1 := by positivity
      have hp1_1 : p1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hp0_0 : 0 ≤ p0 := by positivity
      have hp0_1 : p0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hih1 := ih (a + 1) b c d (by linarith) hb hc hd
      have hih0 := ih a (b + 1) c d ha (by linarith) hc hd
      dsimp only at hih1 hih0
      have hm1 : max p1 q ≤ p1 + (1 - p1) * q := max_le_prob_union hp1_0 hp1_1 hq0 hq1
      have hm0 : max p0 q ≤ p0 + (1 - p0) * q := max_le_prob_union hp0_0 hp0_1 hq0 hq1
      have hcomb1 : value (m + 1) (a + 1) b c d ≤ ((m : ℝ) + 1) * (p1 + (1 - p1) * q) := by
        linarith
      have hcomb0 : value (m + 1) a (b + 1) c d ≤ ((m : ℝ) + 1) * (p0 + (1 - p0) * q) := by
        linarith
      have hmart : p * p1 + (1 - p) * p0 = p := by
        have ha1 : a + 1 + b = a + b + 1 := by ring
        have hb1 : a + (b + 1) = a + b + 1 := by ring
        dsimp only [p1, p0, p]
        rw [ha1, hb1]
        exact martingale_mean ha hb
      have hlin : p * (p1 + (1 - p1) * q) + (1 - p) * (p0 + (1 - p0) * q) = p + (1 - p) * q := by
        linear_combination (1 - q) * hmart
      have h1 : p * (1 + value (m + 1) (a + 1) b c d) ≤ p * (1 + ((m : ℝ) + 1) * (p1 + (1 - p1) * q)) := by
        gcongr
      have h0 : (1 - p) * value (m + 1) a (b + 1) c d ≤ (1 - p) * (((m : ℝ) + 1) * (p0 + (1 - p0) * q)) := by
        exact mul_le_mul_of_nonneg_left hcomb0 (by linarith)
      have heq :
          p * (1 + ((m : ℝ) + 1) * (p1 + (1 - p1) * q)) +
          (1 - p) * (((m : ℝ) + 1) * (p0 + (1 - p0) * q)) =
          p + ((m : ℝ) + 1) * (p + (1 - p) * q) := by
        linear_combination ((m : ℝ) + 1) * hlin
      rw [Nat.cast_succ]
      linarith [le_max_left p q]
    · -- pullSecond (m + 1)
      unfold pullSecond
      rw [hdq]
      set q1 := (c + 1) / (c + 1 + d)
      set q0 := c / (c + (d + 1))
      have hq1_0 : 0 ≤ q1 := by positivity
      have hq1_1 : q1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hq0_0 : 0 ≤ q0 := by positivity
      have hq0_1 : q0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hih1 := ih a b (c + 1) d ha hb (by linarith) hd
      have hih0 := ih a b c (d + 1) ha hb hc (by linarith)
      dsimp only at hih1 hih0
      have hm1 : max p q1 ≤ p + (1 - p) * q1 := max_le_prob_union hp0 hp1 hq1_0 hq1_1
      have hm0 : max p q0 ≤ p + (1 - p) * q0 := max_le_prob_union hp0 hp1 hq0_0 hq0_1
      have hcomb1 : value (m + 1) a b (c + 1) d ≤ ((m : ℝ) + 1) * (p + (1 - p) * q1) := by
        linarith
      have hcomb0 : value (m + 1) a b c (d + 1) ≤ ((m : ℝ) + 1) * (p + (1 - p) * q0) := by
        linarith
      have hmart : q * q1 + (1 - q) * q0 = q := by
        have hc1 : c + 1 + d = c + d + 1 := by ring
        have hd1 : c + (d + 1) = c + d + 1 := by ring
        dsimp only [q1, q0, q]
        rw [hc1, hd1]
        exact martingale_mean hc hd
      have hlin : q * (p + (1 - p) * q1) + (1 - q) * (p + (1 - p) * q0) = p + (1 - p) * q := by
        linear_combination (1 - p) * hmart
      have h1 : q * (1 + value (m + 1) a b (c + 1) d) ≤ q * (1 + ((m : ℝ) + 1) * (p + (1 - p) * q1)) := by
        gcongr
      have h0 : (1 - q) * value (m + 1) a b c (d + 1) ≤ (1 - q) * (((m : ℝ) + 1) * (p + (1 - p) * q0)) := by
        exact mul_le_mul_of_nonneg_left hcomb0 (by linarith)
      have heq :
          q * (1 + ((m : ℝ) + 1) * (p + (1 - p) * q1)) +
          (1 - q) * (((m : ℝ) + 1) * (p + (1 - p) * q0)) =
          q + ((m : ℝ) + 1) * (p + (1 - p) * q) := by
        linear_combination ((m : ℝ) + 1) * hlin
      rw [Nat.cast_succ]
      linarith [le_max_right p q]

theorem h1 : OMA.R_finance_berry_two_armed_bandit_R3.H1 := by
  intro n a b c d ha hb hc hd heq hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs : 0 < a + b := by linarith
  have ht : 0 < c + d := by linarith
  set p := a / (a + b)
  have hp_eq : c / (c + d) = p := heq.symm
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hbp : b / (a + b) = 1 - p := by dsimp only [p]; field_simp; ring
  have hdp : d / (c + d) = 1 - p := by rw [← hp_eq]; field_simp; ring
  -- Lower bound on pullFirst (m + 1) a b c d
  have hfirst : ((↑(m + 1) : ℝ) + 1) * p + (↑(m + 1) : ℝ) * p * (1 - p) / (a + b + 1) ≤
      pullFirst (m + 1) a b c d := by
    unfold pullFirst
    rw [hbp]
    have h1 := value_ge_first (m + 1) (a + 1) b c d (by linarith) hb
    have h2 := value_ge_second (m + 1) a (b + 1) c d hc hd
    rw [hp_eq] at h2
    have hstep :
        p * (1 + (↑(m + 1) : ℝ) * ((a + 1) / (a + 1 + b))) + (1 - p) * ((↑(m + 1) : ℝ) * p) ≤
        p * (1 + value (m + 1) (a + 1) b c d) + (1 - p) * value (m + 1) a (b + 1) c d := by
      have ha' := mul_le_mul_of_nonneg_left (add_le_add_left h1 1) hp0
      have hb' := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
      linarith
    refine le_trans ?_ hstep
    apply le_of_eq
    have ha1 : a + 1 + b = a + b + 1 := by ring
    rw [ha1]
    dsimp only [p]
    have hs1 : a + b + 1 ≠ 0 := by linarith
    have hs0 : a + b ≠ 0 := by linarith
    field_simp
    ring
  -- Upper bound on pullSecond (m + 1) a b c d
  have hsecond : pullSecond (m + 1) a b c d ≤
      ((↑(m + 1) : ℝ) + 1) * p + p * (1 - p) * ((↑(m + 1) : ℝ) - (c + d) / (c + d + 1)) := by
    unfold pullSecond
    rw [hp_eq, hdp]
    set q1 := (c + 1) / (c + 1 + d)
    set q0 := c / (c + (d + 1))
    have h1 := value_le_upper_succ m a b (c + 1) d ha hb (by linarith) hd
    have h0 := value_le_upper_succ m a b c (d + 1) ha hb hc (by linarith)
    dsimp only at h1 h0
    have hq1_ge : p ≤ q1 := by
      rw [← hp_eq]
      dsimp only [q1]
      rw [div_le_div_iff₀ ht (by linarith)]
      nlinarith
    have hq0_le : q0 ≤ p := by
      rw [← hp_eq]
      dsimp only [q0]
      rw [div_le_div_iff₀ (by linarith) ht]
      nlinarith
    rw [max_eq_right hq1_ge] at h1
    rw [max_eq_left hq0_le] at h0
    have hstep :
        p * (1 + value (m + 1) a b (c + 1) d) + (1 - p) * value (m + 1) a b c (d + 1) ≤
        p * (1 + (q1 + (m : ℝ) * (p + (1 - p) * q1))) +
        (1 - p) * (p + (m : ℝ) * (p + (1 - p) * q0)) := by
      have ha' := mul_le_mul_of_nonneg_left (add_le_add_left h1 1) hp0
      have hb' := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - p)
      linarith
    refine le_trans hstep ?_
    apply le_of_eq
    have hc1 : c + 1 + d = c + d + 1 := by ring
    have hd1 : c + (d + 1) = c + d + 1 := by ring
    dsimp only [q1, q0]
    rw [hc1, hd1, ← hp_eq, Nat.cast_succ]
    have ht1 : c + d + 1 ≠ 0 := by linarith
    have ht0 : c + d ≠ 0 := by linarith
    field_simp
    ring
  -- Monotonicity: (c+d)/(c+d+(m+1)) <= (c+d)/(c+d+1)
  have hmono : (c + d) / (c + d + (↑(m + 1) : ℝ)) ≤ (c + d) / (c + d + 1) := by
    have hm1 : (1 : ℝ) ≤ (↑(m + 1) : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hcomb :
      p * (1 - p) * ((c + d) / (c + d + (↑(m + 1) : ℝ)) - (↑(m + 1) : ℝ) * (a + b) / (a + b + 1)) ≤
      (↑(m + 1) : ℝ) * p * (1 - p) / (a + b + 1) -
      p * (1 - p) * ((↑(m + 1) : ℝ) - (c + d) / (c + d + 1)) := by
    have hs1 : a + b + 1 ≠ 0 := by linarith
    have hdiff :
        (↑(m + 1) : ℝ) * p * (1 - p) / (a + b + 1) -
        p * (1 - p) * ((↑(m + 1) : ℝ) - (c + d) / (c + d + 1)) -
        p * (1 - p) * ((c + d) / (c + d + (↑(m + 1) : ℝ)) - (↑(m + 1) : ℝ) * (a + b) / (a + b + 1)) =
        p * (1 - p) * ((c + d) / (c + d + 1) - (c + d) / (c + d + (↑(m + 1) : ℝ))) := by
      field_simp
      ring
    nlinarith [mul_nonneg hpp (sub_nonneg.mpr hmono)]
  linarith

end OMA.P_finance_berry_two_armed_bandit_R3_H1

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3.H1 :=
  OMA.P_finance_berry_two_armed_bandit_R3_H1.h1
