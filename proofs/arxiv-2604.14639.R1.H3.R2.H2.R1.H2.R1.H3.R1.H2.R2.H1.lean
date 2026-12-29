import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2

-- Step arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2
-- Credit: @DavetheSlayer

open Finset
open OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2

namespace Arxiv260414639H1

private lemma prefix_bound_tight (k l : ℕ) (hl : 4 ≤ l) (h : ℝ)
    (hh : ((k : ℝ) + 1) * h = 1) (hh0 : 0 ≤ h) :
    (2 : ℝ) ^ l * ((3 * k + 1).choose k : ℝ) ^ l ≤
      ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
        (∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l) := by
  let w (i : ℕ) := ((3 * k + 1).choose i : ℝ) ^ l
  let v (i : ℕ) := if i = 0 then (0 : ℝ) else w (i - 1)
  let u (i : ℕ) := (k : ℝ) + 1 - i
  have w0 (i) : 0 ≤ w i := by unfold w; positivity
  have h2l_gt : (1 : ℝ) < (2 : ℝ) ^ l := by
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ l := by
      have : 2 ^ 4 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      exact_mod_cast this
    linarith
  have hle1 : h ≤ 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have b (i : ℕ) (hi : i ∈ range (k + 1)) :
      (2 : ℝ) ^ l * v i ≤ w i ∧
        w i - (2 : ℝ) ^ l * v i ≤ (l : ℝ) * h * ((3 / 2 * u i - 1 / 2) * w i) := by
    cases i with
    | zero =>
      have hl4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hw : (1 : ℝ) ≤ (l : ℝ) * h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) := by
        have hstep : h * (3 / 2 * ((k : ℝ) + 1) - 1 / 2) = 3 / 2 - h / 2 := by
          linear_combination (3 / 2 : ℝ) * hh
        rw [mul_assoc, hstep]
        nlinarith
      simp only [v, if_true, u, Nat.cast_zero, sub_zero, mul_zero, sub_zero]
      rw [← mul_assoc]
      exact ⟨w0 0, le_mul_of_one_le_left (w0 0) hw⟩
    | succ i =>
      have ik : i + 1 ≤ k := by simpa using hi
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast ik
      let q := 2 * ((i : ℝ) + 1) / (3 * k + 1 - i)
      have pos : 0 < 3 * (k : ℝ) + 1 - i := by linarith
      have q0 : 0 ≤ q := div_nonneg (by positivity) pos.le
      have q1 : q ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
      have qa : 1 - q ≤ h * (3 / 2 * u (i + 1) - 1 / 2) := by
        have hsub : 1 - q = (3 * ((k : ℝ) - i) - 1) / (3 * k + 1 - i) := by
          unfold q
          field_simp [pos.ne']
          ring
        rw [hsub, div_le_iff₀ pos]
        have hu_eq : 3 / 2 * u (i + 1) - 1 / 2 = (3 * ((k : ℝ) - i) - 1) / 2 := by
          unfold u; push_cast; ring
        rw [hu_eq]
        have hnum : 0 ≤ 3 * ((k : ℝ) - i) - 1 := by linarith
        have hden : 2 * ((k : ℝ) + 1) ≤ 3 * (k : ℝ) + 1 - i := by linarith
        have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg hh0 hnum)
        have hcancel : h * (3 * ((k : ℝ) - i) - 1) * (2 * ((k : ℝ) + 1)) =
            2 * (3 * ((k : ℝ) - i) - 1) := by
          linear_combination 2 * (3 * ((k : ℝ) - i) - 1) * hh
        linarith
      have eq : q * ((3 * k + 1).choose (i + 1) : ℝ) = 2 * ((3 * k + 1).choose i : ℝ) := by
        have ch := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) i)
        push_cast [Nat.cast_sub (show i ≤ 3 * k + 1 by omega)] at ch
        unfold q
        rw [div_mul_eq_mul_div, div_eq_iff pos.ne']
        linarith only [ch]
      have e : (2 : ℝ) ^ l * v (i + 1) = q ^ l * w (i + 1) := by
        simp only [v, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, w, ← mul_pow, eq]
      have hq := one_add_mul_le_pow (a := q - 1) (by linarith) l
      rw [show 1 + (q - 1) = q by ring] at hq
      constructor
      · rw [e]
        exact mul_le_of_le_one_left (w0 _) (pow_le_one₀ q0 q1)
      · rw [e, ← one_sub_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (w0 _)
        linarith only [hq, mul_le_mul_of_nonneg_left qa (Nat.cast_nonneg (α := ℝ) l)]
  have vs : ∑ i ∈ range (k + 1), v i = ∑ i ∈ range k, w i := by
    rw [sum_range_succ']; simp [v]
  have ws : ∑ i ∈ range (k + 1), u i * v i =
      (∑ i ∈ range (k + 1), u i * w i) - ∑ i ∈ range (k + 1), w i := by
    rw [sum_range_succ', ← sum_sub_distrib, sum_range_succ]
    have eq (i : ℕ) : u (i + 1) * v (i + 1) = u i * w i - w i := by
      simp [u, v]; ring
    simp only [eq, v, if_true, mul_zero, add_zero]
    have uk : u k = 1 := by unfold u; ring
    rw [uk, one_mul, sub_self, add_zero]
  have hW : ((2 : ℝ) ^ l - 1) * (∑ i ∈ range (k + 1), u i * w i) ≤
      (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), w i := by
    have h1 : (2 : ℝ) ^ l * ∑ i ∈ range (k + 1), u i * v i ≤ ∑ i ∈ range (k + 1), u i * w i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hik : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa using hi)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (b i hi).1 (by unfold u; linarith)
    rw [ws] at h1
    linarith
  have hW' : ∑ i ∈ range (k + 1), u i * w i ≤
      ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have hlin : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i ≤
      (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * ∑ i ∈ range (k + 1), w i := by
    have hexp : ∑ i ∈ range (k + 1), (3 / 2 * u i - 1 / 2) * w i =
        3 / 2 * (∑ i ∈ range (k + 1), u i * w i) - 1 / 2 * (∑ i ∈ range (k + 1), w i) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hexp]
    have hcoeff : 3 / 2 * ((2 : ℝ) ^ l / ((2 : ℝ) ^ l - 1)) - 1 / 2 =
        ((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1) := by
      field_simp [(show (2 : ℝ) ^ l - 1 ≠ 0 by linarith)]
      ring
    linarith [hW', congrArg (fun x => x * ∑ i ∈ range (k + 1), w i) hcoeff]
  have est := sum_le_sum (s := range (k + 1)) (fun i hi => (b i hi).2)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, vs] at est
  have eq := sum_range_succ w k
  change (2 : ℝ) ^ l * w k ≤
    ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h) *
      ∑ i ∈ range (k + 1), w i
  have hscale := mul_le_mul_of_nonneg_left hlin (show 0 ≤ (l : ℝ) * h by positivity)
  linarith only [est, hscale, congrArg (fun a : ℝ => (2 : ℝ) ^ l * a) eq]

private lemma descent_of_scalar (k l : ℕ) (hl : 4 ≤ l)
    (hph : (l : ℝ) * ((k : ℝ) + 1)⁻¹ ≤ 1 / 4)
    (hd0 : 0 ≤ ((l : ℝ) - 1) * ((l : ℝ) - 2) * ((l : ℝ) + 1) / 24 -
      10 * ((k : ℝ) + 1)⁻¹ * ((l : ℝ) ^ 4 / 100))
    (hc : (l : ℝ) * (1 + (1 - ((k : ℝ) + 1)⁻¹ / 2) ^ l *
        ((2 : ℝ) ^ l - 1 + (l : ℝ) * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * ((k : ℝ) + 1)⁻¹)) <
      ((l : ℝ) * (1 - ((l : ℝ) - 1) * ((k : ℝ) + 1)⁻¹ / 2) +
        (((l : ℝ) - 1) * ((l : ℝ) - 2) * ((l : ℝ) + 1) / 24 -
          10 * ((k : ℝ) + 1)⁻¹ * ((l : ℝ) ^ 4 / 100)) *
        (3 * ((k : ℝ) + 1)⁻¹ ^ 2 - 2 * (l : ℝ) * ((k : ℝ) + 1)⁻¹ ^ 3)) * (2 : ℝ) ^ l) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  let p : ℝ := l
  let h : ℝ := ((k : ℝ) + 1)⁻¹
  let a := (p - 1) * (p - 2) * (p + 1) / 24
  let b := p ^ 4 / 100
  let d := a - 10 * h * b
  let Q := 1 - h / 2
  let C := p * (1 - (p - 1) * h / 2) + d * (3 * h ^ 2 - 2 * p * h ^ 3)
  let U := ∑ i ∈ range (k + 1), ((3 * k + 1).choose i : ℝ) ^ l
  let V := ∑ i ∈ range (k + 1), (k.choose i : ℝ) ^ l
  let W := ∑ i ∈ range (k + 2), ((k + 1).choose i : ℝ) ^ l
  let Y := ∑ i ∈ range (k + 2), ((3 * k + 1).choose i : ℝ) ^ l
  have hl' : 1 ≤ l := by omega
  have hp : 0 < p := by unfold p; positivity
  have hh : ((k : ℝ) + 1) * h = 1 := mul_inv_cancel₀ (by positivity)
  have hh0 : 0 < h := by unfold h; positivity
  have hg : C * 2 ^ l * V ≤ p * W := GP.growth k l hl' p h a b d rfl hh hh0.le hph rfl rfl rfl hd0
  have hu : 0 < U := GP.positive_sum _ _ _
  have hv : 0 < V := GP.positive_sum _ _ _
  have e : ((3 * k + 1).choose (k + 1) : ℝ) = Q * (2 * ((3 * k + 1).choose k : ℝ)) := by
    have ch := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (3 * k + 1) k)
    push_cast [Nat.cast_sub (show k ≤ 3 * k + 1 by omega)] at ch
    unfold Q
    linear_combination h * ch + (2 * ((3 * k + 1).choose k : ℝ) - ((3 * k + 1).choose (k + 1) : ℝ)) * hh
  have hq : 0 ≤ Q := by
    have h1 : h ≤ 1 := by nlinarith [show (0 : ℝ) ≤ k by positivity]
    unfold Q; linarith
  have hy : Y ≤ (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U := by
    unfold Y
    rw [sum_range_succ, e, mul_pow, mul_pow, add_mul, one_mul, mul_assoc (Q ^ l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (prefix_bound_tight k l hl h hh hh0.le) (pow_nonneg hq _))
  have cmp : p * Y < C * 2 ^ l * U := by
    calc p * Y
        ≤ p * ((1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h)) * U) :=
          mul_le_mul_of_nonneg_left hy hp.le
      _ = (p * (1 + Q ^ l * ((2 : ℝ) ^ l - 1 + p * (((2 : ℝ) ^ l + 1 / 2) / ((2 : ℝ) ^ l - 1)) * h))) * U := by ring
      _ < (C * 2 ^ l) * U := mul_lt_mul_of_pos_right hc hu
  have hlt : Y * V < U * W := by
    have h1 : p * (Y * V) < p * (U * W) := by
      calc p * (Y * V) = (p * Y) * V := by ring
        _ < (C * 2 ^ l * U) * V := mul_lt_mul_of_pos_right cmp hv
        _ = U * (C * 2 ^ l * V) := by ring
        _ ≤ U * (p * W) := mul_le_mul_of_nonneg_left hg hu.le
        _ = p * (U * W) := by ring
    exact lt_of_mul_lt_mul_left h1 hp.le
  intro heq
  have hreal : U * W = Y * V := by
    have := congrArg (fun n : ℕ => (n : ℝ)) heq
    simpa [U, V, W, Y] using this
  linarith

private lemma scalar_l4 {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 21) :
    (4 : ℝ) * h ≤ 1 / 4 ∧
    0 ≤ ((4 : ℝ) - 1) * (4 - 2) * (4 + 1) / 24 - 10 * h * (4 ^ 4 / 100) ∧
    (4 : ℝ) * (1 + (1 - h / 2) ^ 4 * ((2 : ℝ) ^ 4 - 1 + 4 * (((2 : ℝ) ^ 4 + 1 / 2) / ((2 : ℝ) ^ 4 - 1)) * h)) <
      ((4 : ℝ) * (1 - (4 - 1) * h / 2) +
        (((4 : ℝ) - 1) * (4 - 2) * (4 + 1) / 24 - 10 * h * (4 ^ 4 / 100)) *
        (3 * h ^ 2 - 2 * 4 * h ^ 3)) * (2 : ℝ) ^ 4 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have h2 : h ^ 2 ≤ h / 21 := by nlinarith
  have h3 : h ^ 3 ≤ h / 441 := by nlinarith
  have h4 : h ^ 4 ≤ h / 9261 := by nlinarith
  have h5 : 0 ≤ h ^ 5 := by positivity
  nlinarith

private lemma scalar_l5 {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 21) :
    (5 : ℝ) * h ≤ 1 / 4 ∧
    0 ≤ ((5 : ℝ) - 1) * (5 - 2) * (5 + 1) / 24 - 10 * h * (5 ^ 4 / 100) ∧
    (5 : ℝ) * (1 + (1 - h / 2) ^ 5 * ((2 : ℝ) ^ 5 - 1 + 5 * (((2 : ℝ) ^ 5 + 1 / 2) / ((2 : ℝ) ^ 5 - 1)) * h)) <
      ((5 : ℝ) * (1 - (5 - 1) * h / 2) +
        (((5 : ℝ) - 1) * (5 - 2) * (5 + 1) / 24 - 10 * h * (5 ^ 4 / 100)) *
        (3 * h ^ 2 - 2 * 5 * h ^ 3)) * (2 : ℝ) ^ 5 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have h2 : h ^ 2 ≤ h / 21 := by nlinarith
  have h3 : h ^ 3 ≤ h / 441 := by nlinarith
  have h4 : h ^ 4 ≤ h / 9261 := by nlinarith
  have h5 : h ^ 5 ≤ h / 194481 := by nlinarith
  have h6 : 0 ≤ h ^ 6 := by positivity
  nlinarith

private lemma scalar_l6 {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 24) :
    (6 : ℝ) * h ≤ 1 / 4 ∧
    0 ≤ ((6 : ℝ) - 1) * (6 - 2) * (6 + 1) / 24 - 10 * h * (6 ^ 4 / 100) ∧
    (6 : ℝ) * (1 + (1 - h / 2) ^ 6 * ((2 : ℝ) ^ 6 - 1 + 6 * (((2 : ℝ) ^ 6 + 1 / 2) / ((2 : ℝ) ^ 6 - 1)) * h)) <
      ((6 : ℝ) * (1 - (6 - 1) * h / 2) +
        (((6 : ℝ) - 1) * (6 - 2) * (6 + 1) / 24 - 10 * h * (6 ^ 4 / 100)) *
        (3 * h ^ 2 - 2 * 6 * h ^ 3)) * (2 : ℝ) ^ 6 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hq : (1 - h / 2) ^ 6 ≤ 1 - 6 * h / 2 + 6 * (6 - 1) * h ^ 2 / 8 :=
    GP.quadratic 6 h h0.le (by linarith)
  have h2 : h ^ 2 ≤ h / 24 := by nlinarith
  have h3 : h ^ 3 ≤ h / 576 := by nlinarith
  have h4 : h ^ 4 ≤ h / 13824 := by nlinarith
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 6 - 1 + 6 * (((2 : ℝ) ^ 6 + 1 / 2) / ((2 : ℝ) ^ 6 - 1)) * h := by positivity
  have hmul := mul_le_mul_of_nonneg_right hq hpos
  nlinarith

private lemma scalar_l7 {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 28) :
    (7 : ℝ) * h ≤ 1 / 4 ∧
    0 ≤ ((7 : ℝ) - 1) * (7 - 2) * (7 + 1) / 24 - 10 * h * (7 ^ 4 / 100) ∧
    (7 : ℝ) * (1 + (1 - h / 2) ^ 7 * ((2 : ℝ) ^ 7 - 1 + 7 * (((2 : ℝ) ^ 7 + 1 / 2) / ((2 : ℝ) ^ 7 - 1)) * h)) <
      ((7 : ℝ) * (1 - (7 - 1) * h / 2) +
        (((7 : ℝ) - 1) * (7 - 2) * (7 + 1) / 24 - 10 * h * (7 ^ 4 / 100)) *
        (3 * h ^ 2 - 2 * 7 * h ^ 3)) * (2 : ℝ) ^ 7 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hq : (1 - h / 2) ^ 7 ≤ 1 - 7 * h / 2 + 7 * (7 - 1) * h ^ 2 / 8 :=
    GP.quadratic 7 h h0.le (by linarith)
  have h2 : h ^ 2 ≤ h / 28 := by nlinarith
  have h3 : h ^ 3 ≤ h / 784 := by nlinarith
  have h4 : h ^ 4 ≤ h / 21952 := by nlinarith
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ 7 - 1 + 7 * (((2 : ℝ) ^ 7 + 1 / 2) / ((2 : ℝ) ^ 7 - 1)) * h := by positivity
  have hmul := mul_le_mul_of_nonneg_right hq hpos
  nlinarith

-- Fast modular binomial verification for small k (1 ≤ k ≤ 26) modulo 251.
private def nextRow (m : ℕ) (row : List ℕ) : List ℕ :=
  1 :: ((row.zipWith (fun a b => (a + b) % m) (row.drop 1)) ++ [1 % m])

private def pascalRow (m : ℕ) : ℕ → List ℕ
  | 0 => [1 % m]
  | n + 1 => nextRow m (pascalRow m n)

private lemma length_nextRow (m : ℕ) (row : List ℕ) (h : 0 < row.length) :
    (nextRow m row).length = row.length + 1 := by
  cases row with
  | nil => simp at h
  | cons a t =>
    simp [nextRow, List.length_zipWith]

private lemma length_pascalRow (m n : ℕ) : (pascalRow m n).length = n + 1 := by
  induction n with
  | zero => simp [pascalRow]
  | succ n ih =>
    rw [pascalRow, length_nextRow m _ (by omega), ih]

private lemma getD_pascalRow (m n i : ℕ) (hm : 1 < m) :
    (pascalRow m n).getD i 0 = n.choose i % m := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [pascalRow]
    | succ i => simp [pascalRow]
  | succ n ih =>
    cases i with
    | zero =>
      simp [pascalRow, nextRow, Nat.mod_eq_of_lt hm]
    | succ i =>
      by_cases hi : i < n
      · have hlen : (pascalRow m n).length = n + 1 := length_pascalRow m n
        have hzip_len : ((pascalRow m n).zipWith (fun a b => (a + b) % m) ((pascalRow m n).drop 1)).length = n := by
          simp [List.length_zipWith, hlen]
        have hget : (nextRow m (pascalRow m n)).getD (i + 1) 0 =
            ((pascalRow m n).getD i 0 + (pascalRow m n).getD (i + 1) 0) % m := by
          simp only [nextRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by omega)]
          rw [List.getElem?_zipWith]
          have h1 : (pascalRow m n)[i]? = some ((pascalRow m n)[i]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have h2 : ((pascalRow m n).drop 1)[i]? = some ((pascalRow m n)[i + 1]'(by omega)) := by
            rw [List.getElem?_drop, Nat.add_comm]
            exact List.getElem?_eq_getElem (l := pascalRow m n) (i := i + 1) (by omega)
          have h3 : (pascalRow m n)[i + 1]? = some ((pascalRow m n)[i + 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [h1, h2, h3]
          rfl
        rw [pascalRow, hget, ih i, ih (i + 1), Nat.choose_succ_succ, ← Nat.add_mod]
      · by_cases heq : i = n
        · subst heq
          have hlen : (pascalRow m i).length = i + 1 := length_pascalRow m i
          have hzip_len : ((pascalRow m i).zipWith (fun a b => (a + b) % m) ((pascalRow m i).drop 1)).length = i := by
            simp [List.length_zipWith, hlen]
          rw [pascalRow]
          simp only [nextRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_append_right (by omega), hzip_len, Nat.sub_self]
          simp [Nat.choose_self]
        · have hgt : n + 1 < i + 1 := by omega
          have hlen : (pascalRow m (n + 1)).length = n + 2 := length_pascalRow m (n + 1)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          simp [Nat.choose_eq_zero_of_lt hgt]

private def powMod (m base : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e + 1 => (powMod m base e * base) % m

private lemma powMod_eq (m base e : ℕ) : powMod m base e = base ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    rw [powMod, ih, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def sumRowPowMod (m l cnt : ℕ) (row : List ℕ) : ℕ :=
  ((row.take cnt).foldl (fun acc x => (acc + powMod m x l) % m) 0)

private lemma foldl_sum_mod (m l : ℕ) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc x => (acc + powMod m x l) % m) init % m =
      (init + (xs.map (fun x => x ^ l)).sum) % m := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, powMod_eq, Nat.mod_add_mod, Nat.add_assoc]
    calc (init + (a ^ l % m + (t.map (fun x => x ^ l)).sum)) % m
        = (init % m + (a ^ l % m + (t.map (fun x => x ^ l)).sum) % m) % m := Nat.add_mod _ _ _
      _ = (init % m + (a ^ l + (t.map (fun x => x ^ l)).sum) % m) % m := by rw [Nat.mod_add_mod (a ^ l)]
      _ = (init + (a ^ l + (t.map (fun x => x ^ l)).sum)) % m := (Nat.add_mod _ _ _).symm

private lemma sumRowPowMod_eq (m l cnt n : ℕ) (hm : 1 < m) (hcnt : cnt ≤ n + 1) :
    sumRowPowMod m l cnt (pascalRow m n) % m =
      (∑ i ∈ range cnt, (n.choose i) ^ l) % m := by
  unfold sumRowPowMod
  rw [foldl_sum_mod, zero_add]
  have hlen : (pascalRow m n).length = n + 1 := length_pascalRow m n
  have hmap : (((pascalRow m n).take cnt).map (fun x => x ^ l)).sum =
      ∑ i ∈ range cnt, ((pascalRow m n).getD i 0) ^ l := by
    have htake_len : ((pascalRow m n).take cnt).length = cnt := by
      rw [List.length_take, hlen, min_eq_left hcnt]
    rw [Finset.sum_range, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [hlen, hcnt])
    intro i hi1 hi2
    have hi_lt : i < (pascalRow m n).length := by
      simp at hi1
      omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    rfl
  rw [hmap]
  have hcongr : ∀ i ∈ range cnt, ((pascalRow m n).getD i 0) ^ l % m = (n.choose i) ^ l % m := by
    intro i _
    rw [getD_pascalRow m n i hm, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl hcongr

private def checkSmall (l k : ℕ) : Bool :=
  let m := 251
  let r3 := pascalRow m (3 * k + 1)
  let rk := pascalRow m k
  let rk1 := pascalRow m (k + 1)
  let A := sumRowPowMod m l (k + 1) r3
  let B := sumRowPowMod m l (k + 2) r3
  let C := sumRowPowMod m l (k + 1) rk
  let D := sumRowPowMod m l (k + 2) rk1
  (A * D) % m != (B * C) % m

private lemma checkSmall_sound (l k : ℕ) (h : checkSmall l k = true) :
    (∑ i ∈ range (k + 1), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 2), ((k + 1).choose i) ^ l) ≠
      (∑ i ∈ range (k + 2), ((3 * k + 1).choose i) ^ l) *
        (∑ i ∈ range (k + 1), (k.choose i) ^ l) := by
  intro heq
  have hm : 1 < 251 := by norm_num
  have hne : (sumRowPowMod 251 l (k + 1) (pascalRow 251 (3 * k + 1)) *
      sumRowPowMod 251 l (k + 2) (pascalRow 251 (k + 1))) % 251 ≠
    (sumRowPowMod 251 l (k + 2) (pascalRow 251 (3 * k + 1)) *
      sumRowPowMod 251 l (k + 1) (pascalRow 251 k)) % 251 := by
    simpa [checkSmall] using h
  have hmod := congrArg (· % 251) heq
  conv_lhs at hmod => rw [Nat.mul_mod]
  conv_rhs at hmod => rw [Nat.mul_mod]
  conv_lhs at hne =>
    rw [Nat.mul_mod,
      sumRowPowMod_eq 251 l (k + 1) (3 * k + 1) hm (by omega),
      sumRowPowMod_eq 251 l (k + 2) (k + 1) hm (by omega)]
  conv_rhs at hne =>
    rw [Nat.mul_mod,
      sumRowPowMod_eq 251 l (k + 2) (3 * k + 1) hm (by omega),
      sumRowPowMod_eq 251 l (k + 1) k hm (by omega)]
  exact hne hmod

set_option maxRecDepth 200000 in
private lemma checkSmall_l4 :
    ∀ k ∈ List.range 20, 1 ≤ k → checkSmall 4 k = true := by decide

set_option maxRecDepth 200000 in
private lemma checkSmall_l5 :
    ∀ k ∈ List.range 20, 1 ≤ k → checkSmall 5 k = true := by decide

set_option maxRecDepth 200000 in
private lemma checkSmall_l6 :
    ∀ k ∈ List.range 23, 1 ≤ k → checkSmall 6 k = true := by decide

set_option maxRecDepth 200000 in
private lemma checkSmall_l7 :
    ∀ k ∈ List.range 27, 1 ≤ k → checkSmall 7 k = true := by decide

end Arxiv260414639H1

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro l k hl hk hl8
  have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  have hl_cases : l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  rcases hl_cases with rfl | rfl | rfl | rfl
  · by_cases hsmall : k < 20
    · exact Arxiv260414639H1.checkSmall_sound 4 k (Arxiv260414639H1.checkSmall_l4 k (List.mem_range.mpr hsmall) hk)
    · have h21 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 21 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (20 : ℝ) ≤ k := by exact_mod_cast (show 20 ≤ k by omega)
        linarith
      obtain ⟨h1, h2, h3⟩ := Arxiv260414639H1.scalar_l4 hpos h21
      exact Arxiv260414639H1.descent_of_scalar k 4 (by norm_num) h1 h2 h3
  · by_cases hsmall : k < 20
    · exact Arxiv260414639H1.checkSmall_sound 5 k (Arxiv260414639H1.checkSmall_l5 k (List.mem_range.mpr hsmall) hk)
    · have h21 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 21 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (20 : ℝ) ≤ k := by exact_mod_cast (show 20 ≤ k by omega)
        linarith
      obtain ⟨h1, h2, h3⟩ := Arxiv260414639H1.scalar_l5 hpos h21
      exact Arxiv260414639H1.descent_of_scalar k 5 (by norm_num) h1 h2 h3
  · by_cases hsmall : k < 23
    · exact Arxiv260414639H1.checkSmall_sound 6 k (Arxiv260414639H1.checkSmall_l6 k (List.mem_range.mpr hsmall) hk)
    · have h24 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 24 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (23 : ℝ) ≤ k := by exact_mod_cast (show 23 ≤ k by omega)
        linarith
      obtain ⟨h1, h2, h3⟩ := Arxiv260414639H1.scalar_l6 hpos h24
      exact Arxiv260414639H1.descent_of_scalar k 6 (by norm_num) h1 h2 h3
  · by_cases hsmall : k < 27
    · exact Arxiv260414639H1.checkSmall_sound 7 k (Arxiv260414639H1.checkSmall_l7 k (List.mem_range.mpr hsmall) hk)
    · have h28 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 28 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        have : (27 : ℝ) ≤ k := by exact_mod_cast (show 27 ≤ k by omega)
        linarith
      obtain ⟨h1, h2, h3⟩ := Arxiv260414639H1.scalar_l7 hpos h28
      exact Arxiv260414639H1.descent_of_scalar k 7 (by norm_num) h1 h2 h3
