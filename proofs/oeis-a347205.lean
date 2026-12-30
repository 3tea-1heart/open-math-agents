import OMAStatements.S_oeis_a347205
import Mathlib

-- Same argument as the merged proof by @Volkopat (core lemma T(2n,k) = T(n - 2^v2(n), k)); the
-- duplicated 2-adic valuation step is one lemma and wt_pos follows from wt_sub.
namespace OMA.P_oeis_a347205

open OMA.S_oeis_a347205

private lemma wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by
  rcases n with _ | n
  · rfl
  · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, wt, show (2 * n + 1 + 1) / 2 = n + 1 by omega]
    omega

private lemma wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  rw [wt, show (2 * n + 1) / 2 = n by omega]
  omega

private lemma sub2 (m : ℕ) (hm : 1 ≤ m) :
    2 * m - 2 ^ padicValNat 2 (2 * m) = 2 * (m - 2 ^ padicValNat 2 m) := by
  rw [padicValNat.mul (by omega) (by omega), padicValNat.self (by omega), pow_add, pow_one,
    Nat.mul_sub_left_distrib]

private lemma wt_sub (n : ℕ) (hn : 1 ≤ n) : wt (n - 2 ^ padicValNat 2 n) + 1 = wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [sub2 m (by omega), wt_two_mul, wt_two_mul]
      exact ih m (by omega) (by omega)
    · rw [padicValNat.eq_zero_of_not_dvd (n := 2 * m + 1) (by omega), pow_zero,
        Nat.add_sub_cancel, wt_two_mul, wt_two_mul_add_one]

-- At k = 1 the summation rule also holds for the initial row.
private lemma T_two_mul (n k : ℕ) (hn : n = 0 → k = 1) :
    T347205 (2 * n) k = ∑ i ∈ Finset.Icc 1 k, T347205 n i := by
  by_cases h : n = 0
  · rw [hn h, h]; simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ 2*n by omega)
  rw [hm, T347205]
  simp only [show ¬(m + 1) % 2 = 1 by omega, ↓reduceIte, show (m + 1) / 2 = n by omega]

private lemma T_two_mul_add_one (n k : ℕ) :
    T347205 (2 * n + 1) k = if k = wt n + 2 then T347205 n (wt n + 1) else T347205 n k := by
  rw [T347205]
  simp only [show (2 * n + 1) % 2 = 1 by omega, ↓reduceIte, show (2 * n + 1) / 2 = n by omega]

-- Core lemma (merged proof): T(2n, k) = T(n - 2^v2(n), k) for n ≥ 1 and 1 ≤ k ≤ wt(n).
private lemma T_eq_sub (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, 1 ≤ k → k ≤ wt n → T347205 (2 * n) k = T347205 (n - 2 ^ padicValNat 2 n) k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk1 hkw
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [wt_two_mul] at hkw
      rw [T_two_mul _ k (by omega), sub2 m (by omega)]
      have bound : m - 2 ^ padicValNat 2 m = 0 → k = 1 := by
        intro h
        have := wt_sub m (by omega)
        rw [h, wt] at this
        omega
      rw [T_two_mul _ k bound]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hi
      exact ih m (by omega) (by omega) i lo (hi.trans hkw)
    · rw [wt_two_mul_add_one] at hkw
      rw [padicValNat.eq_zero_of_not_dvd (n := 2 * m + 1) (by omega), pow_zero, Nat.add_sub_cancel,
        T_two_mul (2 * m + 1) k (by omega), Finset.sum_congr rfl fun i (hi : i ∈ Finset.Icc 1 k) =>
          (T_two_mul_add_one m i).trans (if_neg (by have := Finset.mem_Icc.1 hi; omega))]
      rw [T_two_mul m k (by rintro rfl; rw [wt] at hkw; omega)]

private lemma a_eq_T (n : ℕ) : a347205 n = T347205 n (wt n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [a347205, T347205, wt]
    rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩ <;> rw [a347205]
    · simp only [show ¬(n + 1) % 2 = 1 by omega, ↓reduceIte, show (n + 1) / 2 = m by omega]
      rw [ih m (by omega), ih (m - 2 ^ padicValNat 2 m) (by have := Nat.sub_le m (2 ^ padicValNat 2 m); omega), hm,
        wt_two_mul, T_two_mul m _ (by omega), Finset.sum_Icc_succ_top (by omega),
        ← T_two_mul m _ (by omega),
        T_eq_sub m (by omega) _ (by have := wt_sub m (by omega); omega) le_rfl, wt_sub m (by omega),
        add_comm]
    · simp only [show (n + 1) % 2 = 1 by omega, ↓reduceIte, show (n + 1) / 2 = m by omega]
      rw [ih m (by omega), hm, wt_two_mul_add_one, T_two_mul_add_one, if_pos rfl]

end OMA.P_oeis_a347205

open OMA.S_oeis_a347205 OMA.P_oeis_a347205 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347205.main := fun n => ⟨a_eq_T n, by
  rw [a_eq_T, wt_two_mul, T_two_mul n _ (by rintro rfl; simp [wt])]⟩
