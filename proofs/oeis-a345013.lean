import OMAStatements.S_oeis_a345013

open Polynomial

-- Credit: @LordMike. Shortened from the proof by @Volkopat.

namespace OMA.P_oeis_a345013

open OMA.S_oeis_a345013 Polynomial

private lemma T_eq (m k : ℕ) :
    T345013 (m + 1) k = m.choose k * (2 * (m + 1) - k).choose m := by
  unfold T345013
  have h : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
    linarith [Nat.choose_mul_succ_eq m k]
  rw [Nat.add_sub_cancel, h, mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos m)]

private lemma W1 (m : ℕ) (x : ℤ) :
    ((1 + X : ℤ[X]) ^ (m + 2) * (X + C x) ^ m).coeff m =
      ∑ k ∈ Finset.range (m + 1), (A062196 m k : ℤ) * x ^ k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_one_add_X_pow, coeff_X_add_C_pow, show m - (m - k) = k by omega, Nat.choose_symm hk]
  unfold A062196
  push_cast
  ring

private lemma W2 (m : ℕ) (x : ℤ) :
    ((1 + X : ℤ[X]) ^ (m + 2) * (X + C x) ^ m).coeff m =
      ∑ k ∈ Finset.range (m + 1), (T345013 (m + 1) k : ℤ) * (x - 1) ^ k := by
  rw [show (X + C x : ℤ[X]) = C (x - 1) + (1 + X) by rw [map_sub, map_one]; ring,
    add_pow (C (x - 1)) (1 + X) m, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (1 + X : ℤ[X]) ^ (m + 2) * (C (x - 1) ^ k * (1 + X) ^ (m - k) * (m.choose k : ℤ[X])) =
      C ((m.choose k : ℤ) * (x - 1) ^ k) * (1 + X) ^ (2 * (m + 1) - k) by
    rw [show 2 * (m + 1) - k = m + 2 + (m - k) by omega, pow_add, map_mul, map_pow, map_natCast]; ring,
    coeff_C_mul, coeff_one_add_X_pow, T_eq]
  push_cast
  ring

private lemma coeff_one_sub_X_sq_pow (m k : ℕ) :
    ((1 - X ^ 2 : Polynomial ℤ) ^ m).coeff k =
      if k % 2 = 0 then (-1 : ℤ) ^ (k / 2) * (Nat.choose m (k / 2) : ℤ) else 0 := by
  rw [show (1 - X ^ 2 : ℤ[X]) ^ m = expand ℤ 2 ((1-X)^m) by simp,
    coeff_expand (by decide)]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split <;> [skip; rfl]
  rw [← Polynomial.coeff_coe, show ((↑((1-X : ℤ[X])^m)) : PowerSeries ℤ) =
    PowerSeries.rescale (-1) (↑((1+X : ℤ[X])^m)) by simp [sub_eq_add_neg],
    PowerSeries.coeff_rescale, Polynomial.coeff_coe, coeff_one_add_X_pow]

private lemma choose_two_mul_eq (r : ℕ) :
    2 * Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 2) (r + 1) := by
  rw [show 2*r+2 = 2*r+1+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
  omega

private lemma catalan_eq_diff (s : ℕ) :
    ((2 * (s + 1)).choose (s + 1) : ℤ) - ((2 * (s + 1)).choose s : ℤ) =
      (((2 * (s + 1)).choose (s + 1) / (s + 1 + 1) : ℕ) : ℤ) := by
  have h := Nat.choose_succ_right_eq (2 * (s + 1)) s
  rw [show 2 * (s + 1) - s = s + 2 by omega] at h
  have hz : (((2 * (s + 1)).choose (s + 1) : ℕ) : ℤ) * (s + 1) =
      ((2 * (s + 1)).choose s : ℕ) * (s + 2) := by
    exact_mod_cast h
  push_cast
  symm
  apply Int.ediv_eq_of_eq_mul_right (by positivity)
  linarith

private lemma identity2_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (T345013 (m + 1) k : ℤ) * (-2 : ℤ) ^ k) =
      (-1 : ℤ) ^ ((m + 1) / 2) * (A089849 (m + 1) : ℤ) := by
  have h1 := W2 m (-1)
  rw [show (-1 : ℤ) - 1 = -2 by norm_num] at h1
  rw [← h1]
  have hfac : (1 + X : Polynomial ℤ) ^ (m + 2) * (X + C (-1 : ℤ)) ^ m =
      C ((-1 : ℤ) ^ m) * ((1 + C 2 * X + X ^ 2) *
        (1 - X ^ 2) ^ m) := by
    rw [show m + 2 = 2 + m by omega, pow_add, mul_assoc, ← mul_pow,
      show (1+X : ℤ[X]) * (X + C (-1 : ℤ)) = -1 * (1 - X^2) by simp; ring,
      mul_pow, map_pow, map_neg, map_one, map_ofNat]
    ring
  rw [hfac, coeff_C_mul]
  have hexp : ((1 + C 2 * X + X ^ 2) * (1 - X ^ 2 : Polynomial ℤ) ^ m) =
      (1 - X ^ 2) ^ m + C 2 * (X * (1 - X ^ 2) ^ m) +
        X ^ 2 * (1 - X ^ 2) ^ m := by ring
  rw [hexp, coeff_add, coeff_add, coeff_C_mul]
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · -- m = 2*r, so m + 1 = 2*r + 1 (odd), (m + 1) / 2 = r
    have hneg2r : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    rw [hneg2r, one_mul, coeff_one_sub_X_sq_pow, if_pos (by omega), show (2 * r) / 2 = r by omega]
    unfold A089849
    rw [if_neg (by omega : ¬ (2 * r + 1) % 2 = 0), show (2 * r + 1) / 2 = r by omega]
    cases r with
    | zero =>
      simp
    | succ r' =>
      have hX1 : (X * (1 - X ^ 2 : Polynomial ℤ) ^ (2 * (r' + 1))).coeff (2 * (r' + 1)) = 0 := by
        rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega, coeff_X_mul,
          coeff_one_sub_X_sq_pow, if_neg (by omega)]
      have hX2 : (X ^ 2 * (1 - X ^ 2 : Polynomial ℤ) ^ (2 * (r' + 1))).coeff (2 * (r' + 1)) =
          (-1 : ℤ) ^ r' * (Nat.choose (2 * (r' + 1)) r' : ℤ) := by
        rw [show 2 * (r' + 1) = 2 * r' + 2 by omega, coeff_X_pow_mul,
          coeff_one_sub_X_sq_pow, if_pos (by omega), show (2 * r') / 2 = r' by omega]
      rw [hX1, mul_zero, add_zero, hX2]
      rw [← catalan_eq_diff r', pow_succ]
      ring
  · -- m = 2*r + 1, so m + 1 = 2*r + 2 (even), (m + 1) / 2 = r + 1
    have hneg2r1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hneg2r1, coeff_one_sub_X_sq_pow, if_neg (by omega), zero_add]
    have hX1 : (X * (1 - X ^ 2 : Polynomial ℤ) ^ (2 * r + 1)).coeff (2 * r + 1) =
        (-1 : ℤ) ^ r * (Nat.choose (2 * r + 1) r : ℤ) := by
      rw [coeff_X_mul, coeff_one_sub_X_sq_pow, if_pos (by omega), show (2 * r) / 2 = r by omega]
    have hX2 : (X ^ 2 * (1 - X ^ 2 : Polynomial ℤ) ^ (2 * r + 1)).coeff (2 * r + 1) = 0 := by
      cases r with
      | zero =>
        rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
      | succ r' =>
        rw [show 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 by omega, coeff_X_pow_mul,
          coeff_one_sub_X_sq_pow, if_neg (by omega)]
    rw [hX1, hX2, add_zero]
    unfold A089849
    rw [if_pos (by omega : (2 * r + 1 + 1) % 2 = 0), show (2 * r + 1 + 1) / 2 = r + 1 by omega,
      show 2 * r + 1 + 1 = 2 * r + 2 by omega, ← choose_two_mul_eq r]
    push_cast
    rw [pow_succ]
    ring

theorem solution :
    (∀ (n : ℕ), 1 ≤ n → ∀ x : ℤ,
      (∑ k ∈ Finset.range n, (T345013 n k : ℤ) * (x - 1) ^ k) =
        ∑ k ∈ Finset.range n, (A062196 (n - 1) k : ℤ) * x ^ k) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∑ k ∈ Finset.range n, (T345013 n k : ℤ) * (-2 : ℤ) ^ k) =
        (-1 : ℤ) ^ (n / 2) * (A089849 n : ℤ)) := by
  constructor
  · intro n hn x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact (W2 m x).symm.trans (W1 m x)
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact identity2_succ m

end OMA.P_oeis_a345013

theorem OMA.solution : type_of% @OMA.S_oeis_a345013.main :=
  OMA.P_oeis_a345013.solution
