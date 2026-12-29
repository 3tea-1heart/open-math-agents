import OMAReductions.R_KeithNumber_keith_numbers_infinite_R1_H2_R1

-- Step KeithNumber.keith_numbers_infinite.R1.H2.R1.H1: hypothesis H1 of reduction KeithNumber.keith_numbers_infinite.R1.H2.R1
-- Credit: @C6JW

open Finset

namespace KeithH1Proof

-- 1. Elementary numeric and trigonometric bounds

private lemma pow2_ge_poly (m : ℕ) (hm : 40 ≤ m) : 10000 * (m + 1) ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
      have hm1 : 41 ≤ m + 1 := by omega
      nlinarith [sq_nonneg (m + 1), sq_nonneg ((m + 1) ^ 2)]
    calc 10000 * (m + 1 + 1) ^ 4
        = 10000 * (m + 2) ^ 4 := by ring
      _ ≤ 10000 * (2 * (m + 1) ^ 4) := Nat.mul_le_mul_left 10000 hstep
      _ = 2 * (10000 * (m + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma pow2_ge_4sq (k : ℕ) (hk : 10 ≤ k) : 4 * k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc 4 * (k + 1) ^ 2
        ≤ 4 * (2 * k ^ 2) := Nat.mul_le_mul_left 4 hstep
      _ = 2 * (4 * k ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma pow10_gt_200k (k : ℕ) (hk : 10 ≤ k) : 200 * k ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 200 * (k + 1) ≤ 10 * (200 * k) := by omega
      _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (k + 1) := by ring

private lemma log2_pow10_le (k : ℕ) (hk : 1 ≤ k) :
    Nat.log 2 ((10 ^ k - 1) / (9 * k)) ≤ 4 * k := by
  apply Nat.le_of_lt
  apply Nat.log_lt_of_lt_pow
  · have h1 : 9 * k ≤ 10 ^ k - 1 := by
      have : 10 * k ≤ 10 ^ k := by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          calc 10 * (k + 1) ≤ 10 * (10 * k) := by omega
            _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_left 10 ih
            _ = 10 ^ (k + 1) := by ring
      omega
    exact Nat.ne_of_gt (Nat.div_pos h1 (by omega))
  · calc (10 ^ k - 1) / (9 * k) ≤ 10 ^ k - 1 := Nat.div_le_self _ _
      _ < 10 ^ k := Nat.sub_lt (by positivity) (by omega)
      _ < 16 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = 2 ^ (4 * k) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]

private lemma sin_ge_one_fifth (t : ℝ) (ht1 : (1 / 10 : ℝ) ≤ t) (ht2 : t ≤ 1 / 2) :
    (1 / 5 : ℝ) ≤ Real.sin (Real.pi * t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.pi * t := by nlinarith
  have h2 : Real.pi * t ≤ Real.pi / 2 := by nlinarith
  have h3 := Real.mul_le_sin h1 h2
  have h4 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
  linarith

-- 2. Weight recurrence bounds

private def stepT (w : List ℕ) : List ℕ :=
  let c := w.getLast?.getD 0
  c :: w.dropLast.map (· + c)

private lemma stepT_length (w : List ℕ) (hw : 0 < w.length) : (stepT w).length = w.length := by
  simp only [stepT, List.length_cons, List.length_map, List.length_dropLast]
  omega

private lemma iter_stepT_length (k m : ℕ) (hk : 0 < k) :
    (stepT^[m] (List.replicate k 1)).length = k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [stepT_length _ (by omega), ih]

private lemma getLast?_getD_eq (w : List ℕ) (hw : 0 < w.length) :
    w.getLast?.getD 0 = w.getD (w.length - 1) 0 := by
  rw [List.getLast?_eq_getElem?]
  simp [List.getD_eq_getElem?_getD, hw, Nat.sub_lt hw Nat.zero_lt_one]

private lemma stepT_getD_zero (w : List ℕ) (hw : 0 < w.length) :
    (stepT w).getD 0 0 = w.getD (w.length - 1) 0 := by
  simp only [stepT, List.getD_cons_zero]
  exact getLast?_getD_eq w hw

private lemma stepT_getD_succ (w : List ℕ) (i : ℕ) (hi : i + 1 < w.length) :
    (stepT w).getD (i + 1) 0 = w.getD i 0 + w.getD (w.length - 1) 0 := by
  have hw : 0 < w.length := by omega
  simp only [stepT, List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_dropLast, if_pos (by omega)]
  have h1 : w[i]? = some (w[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [h1]
  simp only [Option.map_some, Option.getD_some]
  rw [getLast?_getD_eq w hw]
  simp [List.getD_eq_getElem?_getD, h1]

private lemma iter_stepT_le (k m : ℕ) (hk : 0 < k) (i : ℕ) (hi : i < k) :
    (stepT^[m] (List.replicate k 1)).getD i 0 ≤ 2 ^ m := by
  induction m generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      if_pos hi, Option.getD_some, pow_zero, le_refl]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set w := stepT^[m] (List.replicate k 1)
    have hlen : w.length = k := iter_stepT_length k m hk
    cases i with
    | zero =>
      rw [stepT_getD_zero w (by omega), hlen]
      calc w.getD (k - 1) 0 ≤ 2 ^ m := ih (k - 1) (by omega)
        _ ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    | succ i =>
      rw [stepT_getD_succ w i (by omega), hlen]
      have h1 := ih i (by omega)
      have h2 := ih (k - 1) (by omega)
      rw [pow_succ]; omega

private lemma iter_stepT_ge (k m : ℕ) (hk : 0 < k) (i : ℕ) (hi : i < k) :
    (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (i + 1) - (m : ℝ) / (2 : ℝ) ^ k) ≤
      ((stepT^[m] (List.replicate k 1)).getD i 0 : ℝ) := by
  induction m generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      if_pos hi, Option.getD_some, pow_zero, Nat.cast_zero, zero_div, sub_zero, one_mul,
      Nat.cast_one]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
    linarith
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set w := stepT^[m] (List.replicate k 1)
    have hlen : w.length = k := iter_stepT_length k m hk
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    cases i with
    | zero =>
      rw [stepT_getD_zero w (by omega), hlen]
      have hlast : (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (k - 1 + 1) - (m : ℝ) / (2 : ℝ) ^ k) ≤ (w.getD (k - 1) 0 : ℝ) := ih (k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hlast
      have hpow : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, ← one_div]
      rw [hpow] at hlast
      have hcalc : (2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ 1 - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) ≤
          (2 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k) := by
        push_cast
        have hdiff : (2 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k) -
            (2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ 1 - ((m : ℝ) + 1) / (2 : ℝ) ^ k) =
            (2 : ℝ) ^ m * (((m : ℝ) + 1) / (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m * (((m : ℝ) + 1) / (2 : ℝ) ^ k) := by positivity
        linarith
      exact le_trans hcalc hlast
    | succ i =>
      rw [stepT_getD_succ w i (by omega), hlen, Nat.cast_add]
      have h1 : (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (i + 1) - (m : ℝ) / (2 : ℝ) ^ k) ≤ (w.getD i 0 : ℝ) := ih i (by omega)
      have hlast : (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (k - 1 + 1) - (m : ℝ) / (2 : ℝ) ^ k) ≤ (w.getD (k - 1) 0 : ℝ) := ih (k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hlast
      have hpow : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, ← one_div]
      rw [hpow] at hlast
      have hcalc : (2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1 + 1) - ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) ≤
          (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (i + 1) - (m : ℝ) / (2 : ℝ) ^ k) +
          (2 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k) := by
        push_cast
        have hdiff : (2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (i + 1) - (m : ℝ) / (2 : ℝ) ^ k) +
            (2 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k) -
            (2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ) ^ (i + 1 + 1) - ((m : ℝ) + 1) / (2 : ℝ) ^ k) =
            (2 : ℝ) ^ m / (2 : ℝ) ^ k := by
          rw [pow_succ (2 : ℝ) m, pow_succ (1 / 2 : ℝ) (i + 1)]; ring
        have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ k := by positivity
        linarith
      have hadd : ((w.getD i 0 + w.getD (k - 1) 0 : ℕ) : ℝ) = (w.getD i 0 : ℝ) + (w.getD (k - 1) 0 : ℝ) := Nat.cast_add _ _
      rw [hadd]
      rw [Nat.cast_add] at hcalc
      exact le_trans hcalc (add_le_add h1 hlast)

private lemma sum_inv_pow2_le (k : ℕ) : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
  have h : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma mu_bounds (k : ℕ) (hk : 100 ≤ k) :
    let P := 10 ^ k
    let j := Nat.log 2 ((P - 1) / (9 * k))
    let w := stepT^[j] (List.replicate k 1)
    let μ := (9 / 2 : ℝ) * (∑ i ∈ Finset.range k, (w.getD i 0 : ℝ)) / (P : ℝ)
    ((1 / 5 : ℝ) ≤ μ ∧ μ ≤ 1 / 2) ∧
    (∀ i < k, (w.getD i 0 : ℝ) / (P : ℝ) ≤ 1 / (9 * (k : ℝ))) := by
  intro P j w μ
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h9k_pos : (0 : ℝ) < 9 * (k : ℝ) := by positivity
  have h2j_le_nat : 2 ^ j ≤ (P - 1) / (9 * k) := by
    apply Nat.pow_log_le_self 2
    have h200 := pow10_gt_200k k (by omega)
    have : 9 * k ≤ P - 1 := by omega
    exact Nat.ne_of_gt (Nat.div_pos this (by omega))
  have h2j_le_real : ((2 ^ j : ℕ) : ℝ) ≤ (P : ℝ) / (9 * (k : ℝ)) := by
    have h1 : 2 ^ j * (9 * k) ≤ P - 1 := Nat.le_trans (Nat.mul_le_mul_right _ h2j_le_nat) (Nat.div_mul_le_self _ _)
    have h2 : 2 ^ j * (9 * k) ≤ P := le_trans h1 (Nat.sub_le P 1)
    have h3 : ((2 ^ j : ℕ) : ℝ) * (9 * (k : ℝ)) ≤ (P : ℝ) := by exact_mod_cast h2
    rw [le_div_iff₀ h9k_pos]
    exact h3
  have hw_le : ∀ i < k, (w.getD i 0 : ℝ) / (P : ℝ) ≤ 1 / (9 * (k : ℝ)) := by
    intro i hi
    have hwi : (w.getD i 0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast iter_stepT_le k j (by omega) i hi
    rw [div_le_div_iff₀ hP_pos h9k_pos, one_mul]
    rw [le_div_iff₀ h9k_pos] at h2j_le_real
    nlinarith
  have hmu_le : μ ≤ 1 / 2 := by
    have hsum : ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) ≤ (k : ℝ) * ((P : ℝ) / (9 * (k : ℝ))) := by
      calc ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ)
          ≤ ∑ _i ∈ Finset.range k, ((P : ℝ) / (9 * (k : ℝ))) := by
            apply Finset.sum_le_sum
            intro i hi
            have h1 := hw_le i (Finset.mem_range.mp hi)
            rw [div_le_iff₀ hP_pos] at h1
            linarith [show (1 / (9 * (k : ℝ))) * (P : ℝ) = (P : ℝ) / (9 * (k : ℝ)) by ring]
        _ = (k : ℝ) * ((P : ℝ) / (9 * (k : ℝ))) := by simp
    have hk_cancel : (k : ℝ) * ((P : ℝ) / (9 * (k : ℝ))) = (P : ℝ) / 9 := by field_simp
    rw [hk_cancel] at hsum
    simp only [μ]
    rw [div_le_iff₀ hP_pos]
    linarith
  have hmu_ge : (1 / 5 : ℝ) ≤ μ := by
    have hj_le : j ≤ 4 * k := log2_pow10_le k (by omega)
    have hkj : (k : ℝ) * (j : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
      have h4sq : 4 * k ^ 2 ≤ 2 ^ k := pow2_ge_4sq k (by omega)
      have h1 : k * j ≤ 2 ^ k := by
        calc k * j ≤ k * (4 * k) := Nat.mul_le_mul_left k hj_le
          _ = 4 * k ^ 2 := by ring
          _ ≤ 2 ^ k := h4sq
      have h2 : (k : ℝ) * (j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
      rw [div_le_one (by positivity)]
      exact h2
    have hsum_ge : ((2 : ℝ) ^ j) * ((k : ℝ) - 2) ≤ ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) := by
      have hterm : ∀ i ∈ Finset.range k,
          (2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ (i + 1) - (j : ℝ) / (2 : ℝ) ^ k) ≤ (w.getD i 0 : ℝ) := by
        intro i hi
        exact iter_stepT_ge k j (by omega) i (Finset.mem_range.mp hi)
      calc ((2 : ℝ) ^ j) * ((k : ℝ) - 2)
          ≤ (2 : ℝ) ^ j * ((k : ℝ) - (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1)) - (k : ℝ) * ((j : ℝ) / (2 : ℝ) ^ k)) := by
            have h1 := sum_inv_pow2_le k
            have h2 : (k : ℝ) * ((j : ℝ) / (2 : ℝ) ^ k) ≤ 1 := by
              rw [← mul_div_assoc]; exact hkj
            have h2j_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
            nlinarith
        _ = ∑ i ∈ Finset.range k, (2 : ℝ) ^ j * (1 - (1 / 2 : ℝ) ^ (i + 1) - (j : ℝ) / (2 : ℝ) ^ k) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) := Finset.sum_le_sum hterm
    have h2j1_gt : (P - 1) / (9 * k) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2j_ge_nat : P ≤ 18 * k * 2 ^ j + 9 * k := by
      have hdiv : P - 1 < 9 * k * ((P - 1) / (9 * k) + 1) := by
        have := Nat.lt_mul_div_succ (P - 1) (show 0 < 9 * k by omega)
        linarith
      have h1 : (P - 1) / (9 * k) + 1 ≤ 2 ^ (j + 1) := h2j1_gt
      have h2 : P - 1 < 9 * k * 2 ^ (j + 1) := lt_of_lt_of_le hdiv (Nat.mul_le_mul_left _ h1)
      have h3 : 9 * k * 2 ^ (j + 1) = 18 * k * 2 ^ j := by rw [pow_succ]; ring
      omega
    have h2j_ge_real : (P : ℝ) ≤ 18 * (k : ℝ) * (2 : ℝ) ^ j + 9 * (k : ℝ) := by exact_mod_cast h2j_ge_nat
    have hP_ge_200k : 200 * (k : ℝ) ≤ (P : ℝ) := by exact_mod_cast pow10_gt_200k k (by omega)
    have h2j_lb : (P : ℝ) * (191 / 200) ≤ 18 * (k : ℝ) * (2 : ℝ) ^ j := by linarith
    have hk_ge : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsum_lb : (P : ℝ) * (2 / 45) ≤ ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) := by
      have h1 : 18 * (k : ℝ) * ((2 : ℝ) ^ j * ((k : ℝ) - 2)) = (18 * (k : ℝ) * (2 : ℝ) ^ j) * ((k : ℝ) - 2) := by ring
      have h2 : (P : ℝ) * (191 / 200) * ((k : ℝ) - 2) ≤ 18 * (k : ℝ) * ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) := by
        nlinarith
      have h3 : 18 * (k : ℝ) * ((P : ℝ) * (2 / 45)) ≤ (P : ℝ) * (191 / 200) * ((k : ℝ) - 2) := by
        nlinarith
      nlinarith
    simp only [μ]
    rw [le_div_iff₀ hP_pos]
    linarith
  exact ⟨⟨hmu_ge, hmu_le⟩, hw_le⟩

-- 3. Digit-independence L2 bound

private lemma sum_fin10_centered : ∑ d : Fin 10, (((d : ℕ) : ℝ) - 9 / 2) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num

private lemma sum_fin10_centered_sq : ∑ d : Fin 10, (((d : ℕ) : ℝ) - 9 / 2) ^ 2 = 165 / 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num

private lemma sum_pi_centered_mul_ne (k : ℕ) (i j : Fin k) (hij : i ≠ j) :
    ∑ d : Fin k → Fin 10, (((d i : ℕ) : ℝ) - 9 / 2) * (((d j : ℕ) : ℝ) - 9 / 2) = 0 := by
  let e := Equiv.piSplitAt i (fun _ : Fin k => Fin 10)
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 10, ∀ y : {a : Fin k // a ≠ i} → Fin 10,
      (((e.symm (x, y) i : ℕ) : ℝ) - 9 / 2) * (((e.symm (x, y) j : ℕ) : ℝ) - 9 / 2) =
      (((x : ℕ) : ℝ) - 9 / 2) * (((y ⟨j, hij.symm⟩ : ℕ) : ℝ) - 9 / 2) := by
    intro x y
    have h1 : e.symm (x, y) i = x := by simp [e]
    have h2 : e.symm (x, y) j = y ⟨j, hij.symm⟩ := by
      simp [e, Equiv.piSplitAt_symm_apply, hij.symm]
    rw [h1, h2]
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin10_centered, zero_mul]

private lemma sum_pi_centered_sq (k : ℕ) (i : Fin k) :
    ∑ d : Fin k → Fin 10, (((d i : ℕ) : ℝ) - 9 / 2) ^ 2 = (10 : ℝ) ^ k * (33 / 4) := by
  let e := Equiv.piSplitAt i (fun _ : Fin k => Fin 10)
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 10, ∀ y : {a : Fin k // a ≠ i} → Fin 10,
      (((e.symm (x, y) i : ℕ) : ℝ) - 9 / 2) ^ 2 = (((x : ℕ) : ℝ) - 9 / 2) ^ 2 := by
    intro x y
    have h1 : e.symm (x, y) i = x := by simp [e]
    rw [h1]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    sum_fin10_centered_sq]
  have hcard : Fintype.card ({a : Fin k // a ≠ i} → Fin 10) = 10 ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  rw [hcard]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hpow : (10 : ℝ) ^ (k - 1) * 10 = (10 : ℝ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  push_cast
  linarith [show (10 : ℝ) ^ (k - 1) * (165 / 2) = ((10 : ℝ) ^ (k - 1) * 10) * (33 / 4) by ring]

private lemma sum_pi_linear_sq (k : ℕ) (α : Fin k → ℝ) :
    ∑ d : Fin k → Fin 10, (∑ i : Fin k, α i * (((d i : ℕ) : ℝ) - 9 / 2)) ^ 2 =
      (10 : ℝ) ^ k * (33 / 4) * ∑ i : Fin k, (α i) ^ 2 := by
  have hexpand : ∀ d : Fin k → Fin 10,
      (∑ i : Fin k, α i * (((d i : ℕ) : ℝ) - 9 / 2)) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k,
        (α i * α j) * ((((d i : ℕ) : ℝ) - 9 / 2) * (((d j : ℕ) : ℝ) - 9 / 2)) := by
    intro d
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin k,
      ∑ d : Fin k → Fin 10, ∑ j : Fin k,
        (α i * α j) * ((((d i : ℕ) : ℝ) - 9 / 2) * (((d j : ℕ) : ℝ) - 9 / 2)) =
      (10 : ℝ) ^ k * (33 / 4) * (α i) ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · rw [← Finset.mul_sum]
      have hsq : ∀ d : Fin k → Fin 10,
          (((d i : ℕ) : ℝ) - 9 / 2) * (((d i : ℕ) : ℝ) - 9 / 2) =
          (((d i : ℕ) : ℝ) - 9 / 2) ^ 2 := fun d => (sq _).symm
      simp_rw [hsq]
      rw [sum_pi_centered_sq k i]
      ring
    · intro j _ hji
      rw [← Finset.mul_sum, sum_pi_centered_mul_ne k i j hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hswap, ← Finset.mul_sum]

private def toDigits (k n : ℕ) : Fin k → Fin 10 :=
  fun i => ⟨(Nat.digits 10 n).reverse.getD i.1 0, by
    rw [List.getD_eq_getElem?_getD]
    cases h : (Nat.digits 10 n).reverse[i.1]? with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      have hmem : v ∈ (Nat.digits 10 n).reverse := List.mem_of_getElem? h
      rw [List.mem_reverse] at hmem
      exact Nat.digits_lt_base (by norm_num) hmem⟩

private lemma digits_len_of_mem_Ico (k n : ℕ) (hk : 1 ≤ k)
    (hn : n ∈ Finset.Ico (10 ^ (k - 1)) (10 ^ k)) :
    (Nat.digits 10 n).length = k := by
  rw [Finset.mem_Ico] at hn
  have hpos : n ≠ 0 := by
    have : 1 ≤ 10 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [Nat.digits_len 10 n (by norm_num) hpos]
  have hlog : Nat.log 10 n = k - 1 := by
    apply le_antisymm
    · exact Nat.le_sub_one_of_lt (Nat.log_lt_of_lt_pow hpos hn.2)
    · exact Nat.le_log_of_pow_le (by norm_num) hn.1
  omega

private lemma toDigits_injOn (k : ℕ) (hk : 1 ≤ k) :
    Set.InjOn (toDigits k) (Finset.Ico (10 ^ (k - 1)) (10 ^ k) : Set ℕ) := by
  intro n hn m hm heq
  have hln : (Nat.digits 10 n).length = k := digits_len_of_mem_Ico k n hk hn
  have hlm : (Nat.digits 10 m).length = k := digits_len_of_mem_Ico k m hk hm
  have hrev : (Nat.digits 10 n).reverse = (Nat.digits 10 m).reverse := by
    apply List.ext_getElem
    · simp [hln, hlm]
    · intro i hi1 hi2
      have hik : i < k := by simp [hln] at hi1; exact hi1
      have hval := congrArg (fun f => (f ⟨i, hik⟩).1) heq
      simp only [toDigits, List.getD_eq_getElem?_getD] at hval
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hval
      simpa using hval
  have hdig : Nat.digits 10 n = Nat.digits 10 m := List.reverse_injective hrev
  rw [← Nat.ofDigits_digits 10 n, ← Nat.ofDigits_digits 10 m, hdig]

private lemma zipWith_sum_nat (k : ℕ) (w l : List ℕ) (hw : w.length = k) (hl : l.length = k) :
    (List.zipWith (· * ·) w l).sum = ∑ i : Fin k, w.getD i.1 0 * l.getD i.1 0 := by
  induction k generalizing w l with
  | zero =>
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hw0; subst hl0; simp
  | succ k ih =>
    cases w with
    | nil => simp at hw
    | cons a w' =>
      cases l with
      | nil => simp at hl
      | cons b l' =>
        simp only [List.length_cons, Nat.succ.injEq] at hw hl
        simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ, Fin.val_zero,
          List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [ih w' l' hw hl]

private lemma F_L1_bound (k : ℕ) (hk : 100 ≤ k) (w : List ℕ) (hwlen : w.length = k)
    (hα : ∀ i < k, (w.getD i 0 : ℝ) / ((10 ^ k : ℕ) : ℝ) ≤ 1 / (9 * (k : ℝ))) :
    let P : ℕ := 10 ^ k
    let F := fun n => (List.zipWith (· * ·) w (Nat.digits 10 n).reverse).sum
    let μ := (9 / 2 : ℝ) * (∑ i ∈ Finset.range k, (w.getD i 0 : ℝ)) / (P : ℝ)
    (1 / (P : ℝ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, |(F n : ℝ) / (P : ℝ) - μ| ≤
      1 / (3 * Real.sqrt (k : ℝ)) := by
  classical
  intro P F μ
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set α : Fin k → ℝ := fun i => (w.getD i.1 0 : ℝ) / (P : ℝ)
  have hμ_eq : μ = ∑ i : Fin k, α i * (9 / 2) := by
    simp only [μ, α]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (w.getD i 0 : ℝ)) k]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hFn_eq : ∀ n ∈ Finset.Ico (10 ^ (k - 1)) P,
      (F n : ℝ) / (P : ℝ) - μ = ∑ i : Fin k, α i * (((toDigits k n i : ℕ) : ℝ) - 9 / 2) := by
    intro n hn
    have hln : (Nat.digits 10 n).reverse.length = k := by
      rw [List.length_reverse]; exact digits_len_of_mem_Ico k n (by omega) hn
    have hF : (F n : ℝ) = ∑ i : Fin k, (w.getD i.1 0 : ℝ) * ((toDigits k n i : ℕ) : ℝ) := by
      simp only [F, toDigits]
      have hnat := zipWith_sum_nat k w (Nat.digits 10 n).reverse hwlen hln
      rw [hnat]
      push_cast
      rfl
    rw [hF, hμ_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]
    ring
  have hL2 : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((F n : ℝ) / (P : ℝ) - μ) ^ 2 ≤
      (P : ℝ) * (1 / (9 * (k : ℝ))) := by
    set g : (Fin k → Fin 10) → ℝ := fun d => (∑ i : Fin k, α i * (((d i : ℕ) : ℝ) - 9 / 2)) ^ 2
    have hsub : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((F n : ℝ) / (P : ℝ) - μ) ^ 2 ≤
        ∑ d : Fin k → Fin 10, g d := by
      have h1 : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((F n : ℝ) / (P : ℝ) - μ) ^ 2 =
          ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, g (toDigits k n) :=
        Finset.sum_congr rfl fun n hn => by simp only [g]; rw [hFn_eq n hn]
      have h2 : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, g (toDigits k n) =
          ∑ d ∈ (Finset.Ico (10 ^ (k - 1)) P).image (toDigits k), g d :=
        (Finset.sum_image (fun a ha b hb h => toDigits_injOn k (by omega) ha hb h)).symm
      have h3 : ∑ d ∈ (Finset.Ico (10 ^ (k - 1)) P).image (toDigits k), g d ≤ ∑ d : Fin k → Fin 10, g d :=
        Finset.sum_le_univ_sum_of_nonneg (fun d => sq_nonneg _)
      linarith
    have hg_eq : ∑ d : Fin k → Fin 10, g d = (10 : ℝ) ^ k * (33 / 4) * ∑ i : Fin k, (α i) ^ 2 :=
      sum_pi_linear_sq k α
    rw [hg_eq] at hsub
    have hαsq : ∑ i : Fin k, (α i) ^ 2 ≤ (k : ℝ) * (1 / (9 * (k : ℝ))) ^ 2 := by
      calc ∑ i : Fin k, (α i) ^ 2
          ≤ ∑ _i : Fin k, (1 / (9 * (k : ℝ))) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have h1 := hα i.1 i.2
            have h0 : 0 ≤ α i := by simp only [α]; positivity
            exact pow_le_pow_left₀ h0 h1 2
        _ = (k : ℝ) * (1 / (9 * (k : ℝ))) ^ 2 := by simp
    have hPcast : ((10 : ℝ) ^ k) = (P : ℝ) := by simp [P]
    rw [hPcast] at hsub
    have hbound : (P : ℝ) * (33 / 4) * ∑ i : Fin k, (α i) ^ 2 ≤ (P : ℝ) * (1 / (9 * (k : ℝ))) := by
      have h1 : (33 / 4 : ℝ) * ((k : ℝ) * (1 / (9 * (k : ℝ))) ^ 2) = 33 / (324 * (k : ℝ)) := by
        field_simp; ring
      have h2 : 33 / (324 * (k : ℝ)) ≤ 1 / (9 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h3 : (33 / 4 : ℝ) * ∑ i : Fin k, (α i) ^ 2 ≤ 1 / (9 * (k : ℝ)) := by nlinarith
      nlinarith
    exact le_trans hsub hbound
  -- Apply Cauchy-Schwarz
  set S := ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, |(F n : ℝ) / (P : ℝ) - μ|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (10 ^ (k - 1)) P)
    (f := fun n => |(F n : ℝ) / (P : ℝ) - μ|)
  have hcard : ((Finset.Ico (10 ^ (k - 1)) P).card : ℝ) ≤ (P : ℝ) := by
    have : (Finset.Ico (10 ^ (k - 1)) P).card ≤ P := by simp [Nat.card_Ico]
    exact_mod_cast this
  have hsq_eq : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, |(F n : ℝ) / (P : ℝ) - μ| ^ 2 =
      ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((F n : ℝ) / (P : ℝ) - μ) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => sq_abs _
  rw [hsq_eq] at hcs
  have hS_sq : (S / (P : ℝ)) ^ 2 ≤ (1 / (3 * Real.sqrt (k : ℝ))) ^ 2 := by
    have h1 : S ^ 2 ≤ (P : ℝ) * ((P : ℝ) * (1 / (9 * (k : ℝ)))) := by
      calc S ^ 2 ≤ ((Finset.Ico (10 ^ (k - 1)) P).card : ℝ) *
            ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((F n : ℝ) / (P : ℝ) - μ) ^ 2 := hcs
        _ ≤ (P : ℝ) * ((P : ℝ) * (1 / (9 * (k : ℝ)))) :=
            mul_le_mul hcard hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hP_pos)
    have h2 : (1 / (3 * Real.sqrt (k : ℝ))) ^ 2 = 1 / (9 * (k : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]; norm_num
    rw [h2, div_pow, div_le_iff₀ (by positivity)]
    linarith [show 1 / (9 * (k : ℝ)) * (P : ℝ) ^ 2 = (P : ℝ) * ((P : ℝ) * (1 / (9 * (k : ℝ)))) by ring]
  have hres := le_of_sq_le_sq hS_sq (by positivity)
  simpa only [one_div, inv_mul_eq_div] using hres

-- 4. Complex exponential bounds and geometric series

private lemma norm_exp_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
    nlinarith [Real.sin_sq_add_cos_sq u]
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hle : 4 * Real.sin (u / 2) ^ 2 ≤ |u| ^ 2 := by
    have h1 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith [show 4 * (u / 2) ^ 2 = u ^ 2 by ring]
  rw [← hsq] at hle
  exact le_of_sq_le_sq hle (abs_nonneg u)

private lemma norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le (x - y)

private lemma norm_one_sub_exp_neg_I_sub_I_le (θ : ℝ) (hθ : 0 ≤ θ) :
    ‖1 - Complex.exp (-(θ : ℂ) * Complex.I) - (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 / 2 := by
  let f : ℝ → ℂ := fun t => 1 - Complex.exp (-(t : ℂ) * Complex.I) - (t : ℂ) * Complex.I
  let f' : ℝ → ℂ := fun t => Complex.I * (Complex.exp (-(t : ℂ) * Complex.I) - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -(s : ℂ) * Complex.I) (-Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const Complex.I
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
        (Complex.exp (-(t : ℂ) * Complex.I) * (-Complex.I)) t := h1.cexp
    have h3 : HasDerivAt (fun s : ℝ => (1 : ℂ) - Complex.exp (-(s : ℂ) * Complex.I))
        (-(Complex.exp (-(t : ℂ) * Complex.I) * (-Complex.I))) t := h2.const_sub (1 : ℂ)
    have h4 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h5 := h3.sub h4
    have h6 : -(Complex.exp (-(t : ℂ) * Complex.I) * -Complex.I) - Complex.I = f' t := by
      simp only [f']; ring
    rwa [h6] at h5
  have hcont : Continuous f' := by
    unfold f'
    continuity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 θ)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  rw [show 1 - Complex.exp (-(θ : ℂ) * Complex.I) - (θ : ℂ) * Complex.I = f θ from rfl, ← hftc]
  have hnorm : ∀ t ∈ Set.Ioc (0 : ℝ) θ, ‖f' t‖ ≤ t := by
    intro t ht
    simp only [f', norm_mul, Complex.norm_I, one_mul]
    have h1 : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have h2 := norm_exp_I_sub_one_le (-t)
    rw [abs_neg, abs_of_pos ht.1] at h2
    exact h2
  calc ‖∫ t in (0 : ℝ)..θ, f' t‖
      ≤ ∫ t in (0 : ℝ)..θ, t :=
        intervalIntegral.norm_integral_le_of_norm_le hθ (Filter.Eventually.of_forall hnorm)
          (continuous_id.intervalIntegrable 0 θ)
    _ = θ ^ 2 / 2 := by simp [integral_id]

private lemma geom_sum_approx (k r : ℕ) (hk : 100 ≤ k) (hr1 : 1 ≤ r) (hr2 : r ≤ Nat.log 2 k) :
    let P : ℕ := 10 ^ k
    let z := Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))
    ‖(1 / (P : ℂ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((z ^ n)⁻¹) ^ r -
      (Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I) - 1) /
        ((2 * Real.pi * (r : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (P : ℝ) := by
  intro P z
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h200 := pow10_gt_200k k (by omega)
  have hr_le_k : r ≤ k := le_trans hr2 (Nat.log_le_self 2 k)
  set θ : ℝ := 2 * Real.pi * (r : ℝ) / (P : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_one : θ ≤ 1 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hrP : 200 * (r : ℝ) ≤ (P : ℝ) := by
      have : 200 * r ≤ P := le_trans (Nat.mul_le_mul_left 200 hr_le_k) h200
      exact_mod_cast this
    simp only [θ]
    rw [div_le_one hP_pos]
    nlinarith
  set q : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hterm : ∀ n : ℕ, ((z ^ n)⁻¹) ^ r = q ^ n := by
    intro n
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
  simp_rw [hterm]
  have h1q_err := norm_one_sub_exp_neg_I_sub_I_le θ (le_of_lt hθ_pos)
  have h1q_lb : θ / 2 ≤ ‖1 - q‖ := by
    have htri : ‖(θ : ℂ) * Complex.I‖ - ‖1 - q‖ ≤ ‖1 - q - (θ : ℂ) * Complex.I‖ := by
      rw [norm_sub_rev (1 - q)]
      exact norm_sub_norm_le ((θ : ℂ) * Complex.I) (1 - q)
    have hnorm_I : ‖(θ : ℂ) * Complex.I‖ = θ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hθ_pos)]
    rw [hnorm_I] at htri
    nlinarith
  have hq_ne : q ≠ 1 := by
    intro hq1
    have : ‖1 - q‖ = 0 := by rw [hq1, sub_self, norm_zero]
    linarith
  have hgeom : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, q ^ n =
      (q ^ (10 ^ (k - 1)) - q ^ P) / (1 - q) := by
    have hle : 10 ^ (k - 1) ≤ P := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := geom_sum_eq hq_ne P
    have h2 := geom_sum_eq hq_ne (10 ^ (k - 1))
    have hsplit : ∑ n ∈ Finset.range P, q ^ n =
        ∑ n ∈ Finset.range (10 ^ (k - 1)), q ^ n + ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, q ^ n :=
      (Finset.sum_range_add_sum_Ico (fun n => q ^ n) hle).symm
    have h3 : ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, q ^ n =
        (q ^ P - 1) / (q - 1) - (q ^ (10 ^ (k - 1)) - 1) / (q - 1) := by
      rw [← h1, ← h2]
      exact eq_sub_of_add_eq' hsplit.symm
    rw [h3]
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne
    have h1q' : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne.symm
    field_simp
    ring
  rw [hgeom]
  have hqP : q ^ P = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (P : ℂ) * (-(θ : ℂ) * Complex.I) = ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [θ]
      push_cast
      have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hqA : q ^ (10 ^ (k - 1)) = Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    have hP10 : (P : ℂ) = (10 ^ (k - 1) : ℕ) * (10 : ℂ) := by
      have : P = 10 ^ (k - 1) * 10 := by
        simp only [P]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      exact_mod_cast this
    push_cast
    rw [hP10]
    have h10ne : ((10 ^ (k - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    field_simp
    push_cast
    ring
  rw [hqP, hqA]
  set num : ℂ := Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I) - 1
  have hnum_le : ‖num‖ ≤ 2 := by
    calc ‖num‖ ≤ ‖Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by
          have h1 : -(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I =
              ((-(2 * Real.pi * (r : ℝ) / 10) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hPθ : (P : ℂ) * ((θ : ℂ) * Complex.I) = (2 * Real.pi * (r : ℝ) : ℂ) * Complex.I := by
    simp only [θ]
    have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    push_cast
    field_simp
  have hdiff : (1 / (P : ℂ)) * (num / (1 - q)) - num / ((2 * Real.pi * (r : ℝ) : ℂ) * Complex.I) =
      num * (((θ : ℂ) * Complex.I - (1 - q)) / ((P : ℂ) * (1 - q) * ((θ : ℂ) * Complex.I))) := by
    rw [← hPθ]
    have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h1qne : (1 - q) ≠ 0 := sub_ne_zero.mpr hq_ne.symm
    have hθne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hθ_pos)
    have hIne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hθIne : (θ : ℂ) * Complex.I ≠ 0 := mul_ne_zero hθne hIne
    field_simp
  rw [hdiff, norm_mul, norm_div, norm_mul, norm_mul, norm_sub_rev ((θ : ℂ) * Complex.I) (1 - q)]
  have hPnorm : ‖(P : ℂ)‖ = (P : ℝ) := by
    rw [Complex.norm_natCast]
  have hθInorm : ‖(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hθ_pos)]
  rw [hPnorm, hθInorm]
  have hfrac : ‖1 - q - (θ : ℂ) * Complex.I‖ / ((P : ℝ) * ‖1 - q‖ * θ) ≤ 1 / (P : ℝ) := by
    have hden_pos : 0 < (P : ℝ) * ‖1 - q‖ * θ := mul_pos (mul_pos hP_pos (by linarith)) hθ_pos
    rw [div_le_div_iff₀ hden_pos hP_pos, one_mul]
    calc ‖1 - q - (θ : ℂ) * Complex.I‖ * (P : ℝ)
        ≤ (θ ^ 2 / 2) * (P : ℝ) := mul_le_mul_of_nonneg_right h1q_err (le_of_lt hP_pos)
      _ = (P : ℝ) * (θ / 2) * θ := by ring
      _ ≤ (P : ℝ) * ‖1 - q‖ * θ := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left h1q_lb (le_of_lt hP_pos)
          · exact le_of_lt hθ_pos
  calc ‖num‖ * (‖1 - q - (θ : ℂ) * Complex.I‖ / ((P : ℝ) * ‖1 - q‖ * θ))
      ≤ 2 * (1 / (P : ℝ)) := mul_le_mul hnum_le hfrac (by positivity) (by norm_num)
    _ = 2 / (P : ℝ) := by ring

-- 5. Dirichlet kernel and integration by parts

private lemma dirichlet_identity (M : ℕ) (t : ℝ) :
    2 * Real.sin (Real.pi * t) * ∑ r ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (r : ℝ) * t) =
      Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) - Real.sin (Real.pi * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (M + 1) ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have htrig : 2 * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * ((M + 1 : ℕ) : ℝ) * t) =
        Real.sin ((2 * ((M + 1 : ℕ) : ℝ) + 1) * Real.pi * t) -
        Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) := by
      have h1 := Real.sin_add ((2 * (M : ℝ) + 2) * Real.pi * t) (Real.pi * t)
      have h2 := Real.sin_sub ((2 * (M : ℝ) + 2) * Real.pi * t) (Real.pi * t)
      have ha : (2 * (M : ℝ) + 2) * Real.pi * t + Real.pi * t =
          (2 * ((M + 1 : ℕ) : ℝ) + 1) * Real.pi * t := by push_cast; ring
      have hb : (2 * (M : ℝ) + 2) * Real.pi * t - Real.pi * t =
          (2 * (M : ℝ) + 1) * Real.pi * t := by ring
      have hc : (2 * (M : ℝ) + 2) * Real.pi * t = 2 * Real.pi * ((M + 1 : ℕ) : ℝ) * t := by
        push_cast; ring
      rw [ha, hc] at h1
      rw [hb, hc] at h2
      linarith
    linarith

private lemma partial_fourier_eq_integral (M : ℕ) (a b : ℝ)
    (ha : (1 / 10 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    ∑ r ∈ Finset.Icc 1 M,
        (Real.sin (2 * Real.pi * (r : ℝ) * a) - Real.sin (2 * Real.pi * (r : ℝ) * b)) /
          (2 * Real.pi * (r : ℝ)) =
      (b - a) / 2 -
        (1 / 2) * ∫ t in a..b, Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
  let F : ℝ → ℝ := fun t => -∑ r ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (r : ℝ) * t) / (2 * Real.pi * (r : ℝ))
  let f : ℝ → ℝ := fun t => -∑ r ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (r : ℝ) * t)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have hsum : HasDerivAt (fun x : ℝ => ∑ r ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * (r : ℝ) * x) / (2 * Real.pi * (r : ℝ)))
        (∑ r ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (r : ℝ) * t)) t := by
      apply HasDerivAt.fun_sum
      intro r hr
      have hrpos : (0 : ℝ) < (r : ℝ) := by
        have := (Finset.mem_Icc.mp hr).1
        positivity
      have hne : 2 * Real.pi * (r : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (r : ℝ) * x) (2 * Real.pi * (r : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (r : ℝ))
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (r : ℝ) * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi * (r : ℝ))
      rwa [mul_div_cancel_right₀ _ hne] at h3
    exact hsum.neg
  have hcont_f : Continuous f := by
    unfold f
    continuity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => hderiv t) (hcont_f.intervalIntegrable a b)
  have hFbFa : F b - F a = ∑ r ∈ Finset.Icc 1 M,
      (Real.sin (2 * Real.pi * (r : ℝ) * a) - Real.sin (2 * Real.pi * (r : ℝ) * b)) /
        (2 * Real.pi * (r : ℝ)) := by
    simp only [F]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hFbFa] at hftc
  rw [← hftc]
  have hfeq : ∀ t ∈ Set.uIcc a b,
      f t = (1 / 2 : ℝ) - (1 / 2) * (Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsin : (1 / 5 : ℝ) ≤ Real.sin (Real.pi * t) := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
    have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := by linarith
    have hid := dirichlet_identity M t
    simp only [f]
    field_simp at hid ⊢
    linarith
  rw [intervalIntegral.integral_congr hfeq]
  have hcont_g : ContinuousOn (fun t : ℝ => Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hsin := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
      linarith
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    ((hcont_g.const_mul (1 / 2 : ℝ)).intervalIntegrable)]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

private lemma dirichlet_integral_bound (M : ℕ) (a b : ℝ)
    (ha : (1 / 10 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (hba : b - a = 1 / 10) :
    |∫ t in a..b, Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
      6 / (2 * (M : ℝ) + 1) := by
  set ω : ℝ := (2 * (M : ℝ) + 1) * Real.pi
  have hω_pos : 0 < ω := by positivity
  let u : ℝ → ℝ := fun t => (Real.sin (Real.pi * t))⁻¹
  let u' : ℝ → ℝ := fun t => -(Real.pi * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
  let v : ℝ → ℝ := fun t => -Real.cos (ω * t) / ω
  let v' : ℝ → ℝ := fun t => Real.sin (ω * t)
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsin : (1 / 5 : ℝ) ≤ Real.sin (Real.pi * t) := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
    have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin (Real.pi * t)).comp t h1
    have h3 := h2.inv hsin_ne
    have h4 : -(Real.cos (Real.pi * t) * Real.pi) / Real.sin (Real.pi * t) ^ 2 = u' t := by
      simp only [u']; ring
    rwa [h4] at h3
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t h1
    have h3 := h2.neg.div_const ω
    have h4 : -(-Real.sin (ω * t) * ω) / ω = v' t := by
      simp only [v']; field_simp
    rwa [h4] at h3
  have hcont_u' : ContinuousOn u' (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg.continuousOn
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hsin := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
      have hne : Real.sin (Real.pi * t) ≠ 0 := by linarith
      exact pow_ne_zero 2 hne
  have hcont_v' : ContinuousOn v' (Set.uIcc a b) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    hcont_u'.intervalIntegrable hcont_v'.intervalIntegrable
  have hrew : (∫ t in a..b, Real.sin ((2 * (M : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)) =
      ∫ t in a..b, u t * v' t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [u, v', ω, div_eq_mul_inv, mul_comm]
  rw [hrew, hibp]
  have hu_le : ∀ t ∈ Set.Icc a b, |u t| ≤ 5 := by
    intro t ht
    have hsin := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
    simp only [u]
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hv_le : ∀ t : ℝ, |v t| ≤ 1 / ω := by
    intro t
    simp only [v]
    rw [abs_div, abs_neg, abs_of_pos hω_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt hω_pos)
  have hu'_le : ∀ t ∈ Set.Icc a b, |u' t| ≤ 25 * Real.pi := by
    intro t ht
    have hsin := sin_ge_one_fifth t (le_trans ha ht.1) (le_trans ht.2 hb)
    simp only [u']
    rw [abs_div, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_pow, abs_of_pos (by linarith : 0 < Real.sin (Real.pi * t))]
    have hsq : (1 / 25 : ℝ) ≤ (Real.sin (Real.pi * t)) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have hcos := Real.abs_cos_le_one (Real.pi * t)
    nlinarith [Real.pi_pos]
  have hint_le : |∫ t in a..b, u' t * v t| ≤ (1 / 10) * (25 * Real.pi / ω) := by
    have hbound : ∀ t ∈ Set.Ioc a b, ‖u' t * v t‖ ≤ 25 * Real.pi / ω := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hu'_le t ⟨le_of_lt ht.1, ht.2⟩
      have h2 := hv_le t
      calc |u' t| * |v t| ≤ (25 * Real.pi) * (1 / ω) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 25 * Real.pi / ω := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 25 * Real.pi / ω) (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        exact hbound t ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hnorm
    linarith
  have hub : |u b * v b| ≤ 5 / ω := by
    rw [abs_mul]
    calc |u b| * |v b| ≤ 5 * (1 / ω) := mul_le_mul (hu_le b ⟨hab, le_rfl⟩) (hv_le b) (abs_nonneg _) (by norm_num)
      _ = 5 / ω := by ring
  have hua : |u a * v a| ≤ 5 / ω := by
    rw [abs_mul]
    calc |u a| * |v a| ≤ 5 * (1 / ω) := mul_le_mul (hu_le a ⟨le_rfl, hab⟩) (hv_le a) (abs_nonneg _) (by norm_num)
      _ = 5 / ω := by ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc |u b * v b - u a * v a - ∫ t in a..b, u' t * v t|
      ≤ |u b * v b - u a * v a| + |∫ t in a..b, u' t * v t| := abs_sub _ _
    _ ≤ |u b * v b| + |u a * v a| + |∫ t in a..b, u' t * v t| := by
        linarith [abs_sub (u b * v b) (u a * v a)]
    _ ≤ 5 / ω + 5 / ω + (1 / 10) * (25 * Real.pi / ω) := by linarith
    _ = (10 + (5 / 2) * Real.pi) / ((2 * (M : ℝ) + 1) * Real.pi) := by simp only [ω]; ring
    _ ≤ 6 / (2 * (M : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

end KeithH1Proof

theorem OMA.solution : OMA.R_KeithNumber_keith_numbers_infinite_R1_H2_R1.H1 := by
  refine ⟨2 ^ 40, fun k hk => ?_⟩
  intro P j T w F z A
  have hk100 : 100 ≤ k := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hT_eq : T = KeithH1Proof.stepT := rfl
  have hw_eq : w = KeithH1Proof.stepT^[j] (List.replicate k 1) := by
    simp only [w, hT_eq]
  set M : ℕ := Nat.log 2 k
  have hM_ge : 40 ≤ M := by
    exact Nat.le_log_of_pow_le (by norm_num) hk
  have hM_lt_P : M < P := by
    have h1 : M ≤ k := Nat.log_le_self 2 k
    have h2 : 200 * k ≤ P := KeithH1Proof.pow10_gt_200k k (by omega)
    omega
  have hfilter : (Finset.range P).filter (fun r => r ≤ M) = Finset.range (M + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  -- Split r = 0 and 1 <= r <= M
  have hsplit : ∑ r ∈ Finset.range (M + 1), A r = A 0 + ∑ r ∈ Finset.Icc 1 M, A r := by
    have h1 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
    rw [h1, Finset.sum_insert hnot]
  rw [hsplit, add_div]
  -- Evaluate A 0 / P = 9 / 10
  have hA0 : A 0 / (P : ℝ) = 9 / 10 := by
    simp only [A, pow_zero, Complex.one_re, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hP10 : P = 10 * 10 ^ (k - 1) := by
      simp only [P]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsub : P - 10 ^ (k - 1) = 9 * 10 ^ (k - 1) := by omega
    rw [hsub]
    have h10ne : ((10 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hPcast : (P : ℝ) = 10 * ((10 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hP10
    rw [hPcast]
    push_cast
    field_simp
  rw [hA0]
  -- Mean mu and its bounds
  set μ : ℝ := (9 / 2 : ℝ) * (∑ i ∈ Finset.range k, (w.getD i 0 : ℝ)) / (P : ℝ)
  have hmu_bounds := KeithH1Proof.mu_bounds k hk100
  have hmu_ge : (1 / 5 : ℝ) ≤ μ := by simpa only [μ, hw_eq] using hmu_bounds.1.1
  have hmu_le : μ ≤ 1 / 2 := by simpa only [μ, hw_eq] using hmu_bounds.1.2
  have hL1 : (1 / (P : ℝ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, |(F n : ℝ) / (P : ℝ) - μ| ≤
      1 / (3 * Real.sqrt (k : ℝ)) := by
    have hwlen : w.length = k := by rw [hw_eq]; exact KeithH1Proof.iter_stepT_length k j (by omega)
    have hα : ∀ i < k, (w.getD i 0 : ℝ) / ((10 ^ k : ℕ) : ℝ) ≤ 1 / (9 * (k : ℝ)) := by
      simpa only [hw_eq] using hmu_bounds.2
    exact KeithH1Proof.F_L1_bound k hk100 w hwlen hα
  -- Per-r lower bound on A r / P
  have hAr_lb : ∀ r ∈ Finset.Icc 1 M,
      (Real.sin (2 * Real.pi * (r : ℝ) * (μ - 1 / 10)) - Real.sin (2 * Real.pi * (r : ℝ) * μ)) /
        (2 * Real.pi * (r : ℝ)) -
      2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) - 2 / (P : ℝ) ≤ A r / (P : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ M := (Finset.mem_Icc.mp hr).2
    -- Complex sum S_r = (1/P) * sum (z^(F n) / z^n)^r
    set Sr : ℂ := (1 / (P : ℂ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((z ^ F n) / (z ^ n)) ^ r
    have hSr_re : Sr.re = A r / (P : ℝ) := by
      simp only [Sr, A, one_div]
      have hcast : ((P : ℂ))⁻¹ = (((P : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum, inv_mul_eq_div]
    -- Approximate by constant exp(2*pi*i*r*mu) * (1/P) * sum (z^n)^(-r)
    set Tr : ℂ := Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I) *
      ((1 / (P : ℂ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, ((z ^ n)⁻¹) ^ r)
    set Ur : ℂ := Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I) *
      ((Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I) - 1) /
        ((2 * Real.pi * (r : ℝ) : ℂ) * Complex.I))
    have hUr_re : Ur.re =
        (Real.sin (2 * Real.pi * (r : ℝ) * (μ - 1 / 10)) - Real.sin (2 * Real.pi * (r : ℝ) * μ)) /
          (2 * Real.pi * (r : ℝ)) := by
      have hnum : Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I) *
          (Complex.exp (-(2 * Real.pi * (r : ℝ) / 10 : ℝ) * Complex.I) - 1) =
          Complex.exp ((2 * Real.pi * (r : ℝ) * (μ - 1 / 10) : ℝ) * Complex.I) -
          Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hUr_eq : Ur = (Complex.exp ((2 * Real.pi * (r : ℝ) * (μ - 1 / 10) : ℝ) * Complex.I) -
          Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I)) * (-Complex.I) /
          ((2 * Real.pi * (r : ℝ) : ℝ) : ℂ) := by
        simp only [Ur]
        rw [mul_div_assoc', hnum]
        have hrne : (2 * Real.pi * (r : ℝ) : ℂ) ≠ 0 := by
          have : (0 : ℝ) < 2 * Real.pi * (r : ℝ) := by positivity
          exact_mod_cast ne_of_gt this
        have hIne : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast
        field_simp
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hUr_eq, Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_neg, mul_one, zero_sub, neg_neg,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im]
    -- Bound ‖Sr - Tr‖
    have hSr_Tr : ‖Sr - Tr‖ ≤ 2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) := by
      have hsub : Sr - Tr = (1 / (P : ℂ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
          ((z ^ F n) ^ r - Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I)) * ((z ^ n)⁻¹) ^ r := by
        simp only [Sr, Tr]
        rw [mul_left_comm, ← mul_sub]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_eq_mul_inv, mul_pow, sub_mul]
      rw [hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsum_norm : ‖∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
          ((z ^ F n) ^ r - Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I)) * ((z ^ n)⁻¹) ^ r‖ ≤
          ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
            2 * Real.pi * (r : ℝ) * |(F n : ℝ) / (P : ℝ) - μ| := by
        calc ‖∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, _‖
            ≤ ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
                ‖((z ^ F n) ^ r - Complex.exp ((2 * Real.pi * (r : ℝ) * μ : ℝ) * Complex.I)) * ((z ^ n)⁻¹) ^ r‖ :=
              norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
                2 * Real.pi * (r : ℝ) * |(F n : ℝ) / (P : ℝ) - μ| := by
              apply Finset.sum_le_sum
              intro n _
              rw [norm_mul]
              have hzn : ‖((z ^ n)⁻¹) ^ r‖ = 1 := by
                rw [norm_pow, norm_inv, norm_pow]
                have hz1 : ‖z‖ = 1 := by
                  simp only [z]
                  have : 2 * Real.pi * Complex.I / (P : ℂ) = ((2 * Real.pi / (P : ℝ) : ℝ) : ℂ) * Complex.I := by
                    push_cast; ring
                  rw [this, Complex.norm_exp_ofReal_mul_I]
                rw [hz1, one_pow, inv_one, one_pow]
              rw [hzn, mul_one]
              have hzFn : (z ^ F n) ^ r = Complex.exp ((2 * Real.pi * (r : ℝ) * ((F n : ℝ) / (P : ℝ)) : ℝ) * Complex.I) := by
                simp only [z]
                rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
                congr 1; push_cast; ring
              rw [hzFn]
              have hlip := KeithH1Proof.norm_exp_I_sub_le
                (2 * Real.pi * (r : ℝ) * ((F n : ℝ) / (P : ℝ)))
                (2 * Real.pi * (r : ℝ) * μ)
              have hfac : |2 * Real.pi * (r : ℝ) * ((F n : ℝ) / (P : ℝ)) - 2 * Real.pi * (r : ℝ) * μ| =
                  2 * Real.pi * (r : ℝ) * |(F n : ℝ) / (P : ℝ) - μ| := by
                rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
              linarith
      calc (1 / (P : ℝ)) * ‖∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, _‖
          ≤ (1 / (P : ℝ)) * ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P,
              2 * Real.pi * (r : ℝ) * |(F n : ℝ) / (P : ℝ) - μ| :=
            mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = (2 * Real.pi * (r : ℝ)) * ((1 / (P : ℝ)) *
              ∑ n ∈ Finset.Ico (10 ^ (k - 1)) P, |(F n : ℝ) / (P : ℝ) - μ|) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (2 * Real.pi * (r : ℝ)) * (1 / (3 * Real.sqrt (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = 2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) := by ring
    -- Bound ‖Tr - Ur‖
    have hTr_Ur : ‖Tr - Ur‖ ≤ 2 / (P : ℝ) := by
      simp only [Tr, Ur]
      rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact KeithH1Proof.geom_sum_approx k r hk100 hr1 hr2
    have hre_diff : |Sr.re - Ur.re| ≤ ‖Sr - Ur‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm (Sr - Ur)
    have htri : ‖Sr - Ur‖ ≤ ‖Sr - Tr‖ + ‖Tr - Ur‖ := norm_sub_le_norm_sub_add_norm_sub Sr Tr Ur
    rw [hSr_re, hUr_re] at hre_diff
    linarith [abs_sub_le_iff.mp hre_diff]
  -- Sum the per-r lower bounds over r in Icc 1 M
  have hsum_lb : (∑ r ∈ Finset.Icc 1 M,
      ((Real.sin (2 * Real.pi * (r : ℝ) * (μ - 1 / 10)) - Real.sin (2 * Real.pi * (r : ℝ) * μ)) /
        (2 * Real.pi * (r : ℝ)) -
      2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) - 2 / (P : ℝ))) ≤
      (∑ r ∈ Finset.Icc 1 M, A r) / (P : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hAr_lb
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_lb
  -- Evaluate main trigonometric sum via Dirichlet integral
  have hmain := KeithH1Proof.partial_fourier_eq_integral M (μ - 1 / 10) μ
    (by linarith) (by linarith) hmu_le
  have hdir := KeithH1Proof.dirichlet_integral_bound M (μ - 1 / 10) μ
    (by linarith) (by linarith) hmu_le (by ring)
  have hmain_lb : (1 / 100 : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 M,
        (Real.sin (2 * Real.pi * (r : ℝ) * (μ - 1 / 10)) - Real.sin (2 * Real.pi * (r : ℝ) * μ)) /
          (2 * Real.pi * (r : ℝ)) := by
    rw [hmain]
    have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have h1 : (6 : ℝ) / (2 * (M : ℝ) + 1) ≤ 6 / 81 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 := (abs_le.mp hdir).2
    linarith
  -- Bound concentration error sum
  have herr1 : ∑ r ∈ Finset.Icc 1 M, 2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) ≤ 1 / 20 := by
    have hsum_r : ∑ r ∈ Finset.Icc 1 M, (r : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
      calc ∑ r ∈ Finset.Icc 1 M, (r : ℝ)
          ≤ ∑ _r ∈ Finset.Icc 1 M, ((M + 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro r hr
            have : r ≤ M + 1 := Nat.le_succ_of_le (Finset.mem_Icc.mp hr).2
            exact_mod_cast this
        _ = (M : ℝ) * ((M + 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]; ring
        _ ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have hpoly : 10000 * (M + 1) ^ 4 ≤ k :=
      le_trans (KeithH1Proof.pow2_ge_poly M hM_ge) (Nat.pow_log_le_self 2 (by omega))
    have hpoly_r : (100 * ((M + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt (k : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have : (10000 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 4 ≤ (k : ℝ) := by exact_mod_cast hpoly
      linarith [show (100 * ((M + 1 : ℕ) : ℝ) ^ 2) ^ 2 = 10000 * ((M + 1 : ℕ) : ℝ) ^ 4 by ring]
    have hsqrt_lb : 100 * ((M + 1 : ℕ) : ℝ) ^ 2 ≤ Real.sqrt (k : ℝ) :=
      le_of_sq_le_sq hpoly_r (Real.sqrt_nonneg _)
    have hfac : ∑ r ∈ Finset.Icc 1 M, 2 * Real.pi * (r : ℝ) / (3 * Real.sqrt (k : ℝ)) =
        (2 * Real.pi / (3 * Real.sqrt (k : ℝ))) * ∑ r ∈ Finset.Icc 1 M, (r : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfac]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
    calc (2 * Real.pi / (3 * Real.sqrt (k : ℝ))) * ∑ r ∈ Finset.Icc 1 M, (r : ℝ)
        ≤ (2 * Real.pi / (3 * Real.sqrt (k : ℝ))) * ((M + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ ≤ 1 / 20 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- Bound geometric series error sum
  have herr2 : ∑ _r ∈ Finset.Icc 1 M, 2 / (P : ℝ) ≤ 1 / 20 := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h200 := KeithH1Proof.pow10_gt_200k k (by omega)
    have hM_le_k : M ≤ k := Nat.log_le_self 2 k
    have hMP : 200 * (M : ℝ) ≤ (P : ℝ) := by
      have : 200 * M ≤ P := le_trans (Nat.mul_le_mul_left 200 hM_le_k) h200
      exact_mod_cast this
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    linarith
  linarith
