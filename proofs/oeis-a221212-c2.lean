import OMAStatements.S_oeis_a221212_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a221212_c2

open OMA.S_oeis_a221212_c2 PowerSeries

private def L : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => L (n + 1) + L n

private lemma L_step2 (n : ℕ) : L (n + 4) = 3 * L (n + 2) - L n := by
  have h1 : L (n + 4) = L (n + 3) + L (n + 2) := rfl
  have h2 : L (n + 3) = L (n + 2) + L (n + 1) := rfl
  have h3 : L (n + 2) = L (n + 1) + L n := rfl
  linarith

private lemma psi_sq_lt : (Real.goldenConj : ℝ) ^ 2 < 1 / 2 := by
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  rw [Real.goldenConj]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma psi_sq_pos : 0 < (Real.goldenConj : ℝ) ^ 2 := by
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  rw [Real.goldenConj]
  nlinarith

private lemma psi_sq_le_one : (Real.goldenConj : ℝ) ^ 2 ≤ 1 := by
  linarith [psi_sq_lt]

private lemma phi_pow_fib (n : ℕ) (hn : 1 ≤ n) :
    Real.goldenRatio ^ n = (Nat.fib n : ℝ) * Real.goldenRatio + Nat.fib (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [pow_succ, ih (by omega)]
      simp only [Nat.add_sub_cancel]
      have hfib : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := by
        rw [Nat.fib_add_two]; omega
      rw [hfib]
      push_cast
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      nlinarith

private lemma binet_lucas (n : ℕ) :
    Real.goldenRatio ^ n + Real.goldenConj ^ n = (L n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [L]; norm_num
    | 1 =>
      simp only [pow_one, L, Int.cast_one]
      exact Real.goldenRatio_add_goldenConj
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hp : Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        rw [pow_add, Real.goldenRatio_sq, pow_succ]; ring
      have hq : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by
        rw [pow_add, Real.goldenConj_sq, pow_succ]; ring
      simp only [L, Int.cast_add]
      linarith

private lemma psi_even_pos (k : ℕ) : 0 < Real.goldenConj ^ (2 * k) := by
  rw [pow_mul]
  exact pow_pos psi_sq_pos k

private lemma psi_even_lt_half (k : ℕ) (hk : 1 ≤ k) : Real.goldenConj ^ (2 * k) < 1 / 2 := by
  rw [pow_mul]
  have h1 : (Real.goldenConj ^ 2) ^ k ≤ (Real.goldenConj ^ 2) ^ 1 :=
    pow_le_pow_of_le_one (le_of_lt psi_sq_pos) psi_sq_le_one hk
  rw [pow_one] at h1
  linarith [psi_sq_lt]

private lemma psi_even_pair_lt_half (k : ℕ) (hk : 3 ≤ k) :
    Real.goldenConj ^ (2 * k) + Real.goldenConj ^ (2 * (k - 1)) < 1 / 2 := by
  have h4 : Real.goldenConj ^ 4 < 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    nlinarith [psi_sq_pos, psi_sq_lt]
  have h6 : Real.goldenConj ^ 6 < 1 / 4 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add]
    nlinarith [psi_sq_pos, psi_sq_lt, h4]
  have hle1 : Real.goldenConj ^ (2 * k) ≤ Real.goldenConj ^ 6 := by
    rw [show 2 * k = 2 * k by rfl, pow_mul, show (6 : ℕ) = 2 * 3 by decide, pow_mul]
    exact pow_le_pow_of_le_one (le_of_lt psi_sq_pos) psi_sq_le_one hk
  have hle2 : Real.goldenConj ^ (2 * (k - 1)) ≤ Real.goldenConj ^ 4 := by
    rw [pow_mul, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_of_le_one (le_of_lt psi_sq_pos) psi_sq_le_one (by omega)
  linarith

private lemma round_of_sub_mem {r : ℝ} {z : ℤ} (hpos : 0 < (z : ℝ) - r) (hlt : (z : ℝ) - r < 1 / 2) :
    round r = z := by
  rw [round_eq_iff]
  constructor <;> linarith

private lemma x_even_eq (k : ℕ) (hk : 1 ≤ k) : x (2 * k) = Real.goldenRatio ^ (2 * k) := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [show 2 * (0 + 1) = 2 by decide, x, Real.goldenRatio_sq]
    | succ j =>
      rw [show 2 * (j + 2) = (2 * j) + 4 by omega, x, if_pos (by omega)]
      have hf := phi_pow_fib (2 * j + 4) (by omega)
      rw [show (2 * j + 4) - 1 = 2 * j + 3 by omega] at hf
      exact hf.symm

private lemma a_even (k : ℕ) (hk : 1 ≤ k) : a (2 * k) = L (2 * k) := by
  unfold a
  rw [x_even_eq k hk]
  apply round_of_sub_mem
  · linarith [binet_lucas (2 * k), psi_even_pos k]
  · linarith [binet_lucas (2 * k), psi_even_lt_half k hk]

private lemma a_odd (k : ℕ) (hk : 3 ≤ k) : a (2 * k + 1) = L (2 * k) + L (2 * (k - 1)) := by
  unfold a
  have hx : x (2 * k + 1) = x (2 * k) + x (2 * (k - 1)) := by
    rw [show 2 * k + 1 = (2 * k - 3) + 4 by omega, x, if_neg (by omega)]
    congr 2 <;> omega
  rw [hx, x_even_eq k (by omega), x_even_eq (k - 1) (by omega)]
  apply round_of_sub_mem
  · push_cast
    linarith [binet_lucas (2 * k), binet_lucas (2 * (k - 1)), psi_even_pos k, psi_even_pos (k - 1)]
  · push_cast
    linarith [binet_lucas (2 * k), binet_lucas (2 * (k - 1)), psi_even_pair_lt_half k hk]

private lemma a_0 : a 0 = 0 := by unfold a x; simp
private lemma a_1 : a 1 = 1 := by unfold a x; simp
private lemma a_2 : a 2 = 3 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even 1 (by decide)]; decide
private lemma a_3 : a 3 = 4 := by
  unfold a x
  have hb := binet_lucas 2
  have hl : L 2 = 3 := by decide
  rw [hl] at hb
  have hrel : Real.goldenRatio + 2 = 4 - Real.goldenConj ^ 2 := by
    have := Real.goldenRatio_sq; push_cast at hb; linarith
  rw [hrel]
  apply round_of_sub_mem (z := 4)
  · have h2 := psi_even_pos 1; rw [mul_one] at h2; push_cast; linarith
  · have h2 := psi_even_lt_half 1 (by decide); rw [mul_one] at h2; push_cast; linarith
private lemma a_4 : a 4 = 7 := by rw [show (4 : ℕ) = 2 * 2 by decide, a_even 2 (by decide)]; decide
private lemma a_5 : a 5 = 9 := by
  unfold a
  have hx : x 5 = x 4 + x 2 := rfl
  rw [hx, x_even_eq 2 (by decide), x_even_eq 1 (by decide)]
  have h5 : (1 : ℝ) / 2 < Real.goldenConj ^ 4 + Real.goldenConj ^ 2 := by
    have hq2 : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
    have hq4 : Real.goldenConj ^ 4 = (Real.goldenConj + 1) ^ 2 := by rw [← hq2]; ring
    have h5s : Real.sqrt 5 < 2.24 := by
      have : (5 : ℝ) < 2.24 ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    rw [hq4, hq2, Real.goldenConj]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hlt1 : Real.goldenConj ^ 4 + Real.goldenConj ^ 2 < 3 / 2 := by
    linarith [psi_even_lt_half 2 (by decide), psi_even_lt_half 1 (by decide)]
  rw [round_eq_iff]
  have hb4 := binet_lucas 4
  have hb2 := binet_lucas 2
  have hl4 : L 4 = 7 := by decide
  have hl2 : L 2 = 3 := by decide
  rw [hl4] at hb4; rw [hl2] at hb2
  rw [show (2 * 2 : ℕ) = 4 by rfl, show (2 * 1 : ℕ) = 2 by rfl]
  simp only [Set.mem_Ico]; push_cast at hb4 hb2 ⊢; constructor <;> linarith
private lemma a_6 : a 6 = 18 := by rw [show (6 : ℕ) = 2 * 3 by decide, a_even 3 (by decide)]; decide
private lemma a_7 : a 7 = 25 := by rw [show (7 : ℕ) = 2 * 3 + 1 by decide, a_odd 3 (by decide)]; decide
private lemma a_8 : a 8 = 47 := by rw [show (8 : ℕ) = 2 * 4 by decide, a_even 4 (by decide)]; decide
private lemma a_9 : a 9 = 65 := by rw [show (9 : ℕ) = 2 * 4 + 1 by decide, a_odd 4 (by decide)]; decide

private lemma a_rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 3 * a (n - 2) - a (n - 4) := by
  by_cases hpar : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [a_even k (by omega), show 2 * k - 2 = 2 * (k - 1) by omega, a_even (k - 1) (by omega),
        show 2 * k - 4 = 2 * (k - 2) by omega, a_even (k - 2) (by omega)]
    have h := L_step2 (2 * (k - 2))
    rw [show 2 * (k - 2) + 4 = 2 * k by omega, show 2 * (k - 2) + 2 = 2 * (k - 1) by omega] at h
    exact h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [a_odd k (by omega), show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega, a_odd (k - 1) (by omega),
        show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega, a_odd (k - 2) (by omega)]
    have h1 := L_step2 (2 * (k - 2))
    have h2 := L_step2 (2 * (k - 3))
    rw [show 2 * (k - 2) + 4 = 2 * k by omega, show 2 * (k - 2) + 2 = 2 * (k - 1) by omega] at h1
    rw [show 2 * (k - 3) + 4 = 2 * (k - 1) by omega, show 2 * (k - 3) + 2 = 2 * (k - 2) by omega] at h2
    rw [show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega]
    linarith

private lemma gf_eq :
    mk (fun n => (a n : ℤ)) * ((X ^ 2 - X - 1) * (X ^ 2 + X - 1)) =
      (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ) := by
  have hden : ((X ^ 2 - X - 1 : PowerSeries ℤ) * (X ^ 2 + X - 1)) =
      1 - C 3 * X ^ 2 + X ^ 4 := by simp only [map_ofNat]; ring
  have hrhs : (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ) =
      X ^ 1 + C 3 * X ^ 2 + X ^ 3 - C 2 * X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 7 - X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs]
  ext n
  have hlhs : PowerSeries.coeff n (mk (fun k => (a k : ℤ)) * (1 - C 3 * X ^ 2 + X ^ 4)) =
      (a n : ℤ) - 3 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0) +
        (if 4 ≤ n then (a (n - 4) : ℤ) else 0) := by
    rw [mul_add, mul_sub, mul_one, map_add, map_sub,
      show mk (fun k => (a k : ℤ)) * (C 3 * X ^ 2) = C 3 * (mk (fun k => (a k : ℤ)) * X ^ 2) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk]
  rw [hlhs]
  by_cases hn : n ≤ 9
  · interval_cases n <;> (simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; norm_num; try (simp only [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9]; try norm_num))
  · have hrec := a_rec n (by omega)
    simp only [show 2 ≤ n by omega, show 4 ≤ n by omega, ↓reduceIte,
      map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 7 by omega, show n ≠ 9 by omega,
      mul_zero, add_zero, sub_zero]
    linarith [hrec]

end OMA.P_oeis_a221212_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a221212_c2.main :=
  ⟨OMA.P_oeis_a221212_c2.a_rec, OMA.P_oeis_a221212_c2.gf_eq⟩
