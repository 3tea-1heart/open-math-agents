import OMAStatements.S_oeis_a267588_c2
import Mathlib

namespace OMA.OEISA267588C2

open OMA.S_oeis_a267588_c2

open OMA.S_oeis_a267588_c2

open PowerSeries

theorem rule_right_ones (l : Bool) : rule l true true = true := by
  cases l <;> decide

theorem row_succ (n : ℕ) (i : ℤ) :
    row (n + 1) i = rule (row n (i - 1)) (row n i) (row n (i + 1)) := rfl

theorem row_zero_ne (j : ℤ) (h : j ≠ 0) : row 0 j = false := by
  show decide (j = 0) = false
  exact decide_eq_false h

theorem persist (p : ℤ) (t : ℕ) (h : ∀ i : ℤ, p ≤ i → row t i = true) :
    ∀ i : ℤ, p ≤ i → row (t + 1) i = true := by
  intro i hi
  rw [row_succ, h i hi, h (i + 1) (by omega)]
  exact rule_right_ones _

theorem far (t : ℕ) (ht : 1 ≤ t) : ∀ i : ℤ, 2 ≤ i → row t i = true := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    show rule (row 0 (i - 1)) (row 0 i) (row 0 (i + 1)) = true
    rw [row_zero_ne (i - 1) (by omega), row_zero_ne i (by omega), row_zero_ne (i + 1) (by omega)]
    decide
  | succ t _ ih => exact persist 2 t ih

theorem c_vals : row 0 0 = true ∧ row 1 0 = false ∧ row 2 0 = true ∧ row 3 0 = false ∧
    row 4 0 = false ∧ row 5 0 = true ∧ row 5 1 = true := by
  decide

theorem right5 : ∀ i : ℤ, 0 ≤ i → row 5 i = true := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | h | h
  · subst h
    exact c_vals.2.2.2.2.2.1
  · subst h
    exact c_vals.2.2.2.2.2.2
  · exact far 5 (by norm_num) i h

theorem right (t : ℕ) (ht : 5 ≤ t) : ∀ i : ℤ, 0 ≤ i → row t i = true := by
  induction t, ht using Nat.le_induction with
  | base => exact right5
  | succ t _ ih => exact persist 0 t ih

theorem a_succ (n : ℕ) : a (n + 1) = 10 * a n + (if row (n + 1) 0 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ _ (n + 1), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have ht' : t ≤ n := by
      have := Finset.mem_range.mp ht
      omega
    split_ifs
    · rw [show n + 1 - t = (n - t) + 1 by omega, pow_succ]
      ring
    · rfl
  · simp

theorem a0 : a 0 = 1 := by
  have h : a 0 = if row 0 0 = true then 10 ^ (0 - 0) else 0 := by
    unfold a
    exact Finset.sum_range_one _
  rw [h]
  simp [c_vals.1]

theorem a1 : a 1 = 10 := by
  simpa [a0, c_vals.2.1] using a_succ 0

theorem a2 : a 2 = 101 := by
  simpa [a1, c_vals.2.2.1] using a_succ 1

theorem a3 : a 3 = 1010 := by
  simpa [a2, c_vals.2.2.2.1] using a_succ 2

theorem a4 : a 4 = 10100 := by
  simpa [a3, c_vals.2.2.2.2.1] using a_succ 3

theorem a5 : a 5 = 101001 := by
  simpa [a4, c_vals.2.2.2.2.2.1] using a_succ 4

theorem a_step_one (k : ℕ) (hk : 4 ≤ k) : a (k + 1) = 10 * a k + 1 := by
  rw [a_succ, if_pos (right (k + 1) (by omega) 0 le_rfl)]

theorem main' : 
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X)) = 1 - X + X ^ 2 - X ^ 3 + X ^ 5
    := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e1 : m + 6 - 1 = m + 4 + 1 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e0 : m + 6 = m + 4 + 1 + 1 := by omega
    rw [e1, e2, e0, a_step_one (m + 4 + 1) (by omega), a_step_one (m + 4) (by omega)]
    push_cast
    ring
  · have e : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X))
        = PowerSeries.mk (fun n => (a n : ℤ))
          - (11 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X)
          + (10 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X * X) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [e]
    ext n
    simp only [map_add, map_sub, map_nsmul]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with
      h | h | h | h | h | h | h
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, a0]
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, coeff_succ_mul_X, a0, a1]
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, coeff_succ_mul_X, a0, a1, a2]
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, coeff_succ_mul_X, a1, a2, a3]
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, coeff_succ_mul_X, a2, a3, a4]
    · subst h
      simp [coeff_one, coeff_X, coeff_X_pow, coeff_succ_mul_X, a3, a4, a5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 + 1 + 1 := ⟨n - 6, by omega⟩
      have n0 : ¬ (m + 4 + 1 + 1 = 0) := by omega
      have n1 : ¬ (m + 4 + 1 + 1 = 1) := by omega
      have n2 : ¬ (m + 4 + 1 + 1 = 2) := by omega
      have n3 : ¬ (m + 4 + 1 + 1 = 3) := by omega
      have n5 : ¬ (m + 4 + 1 + 1 = 5) := by omega
      simp only [coeff_succ_mul_X, coeff_mk, coeff_one, coeff_X, coeff_X_pow]
      rw [if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n5,
        a_step_one (m + 4 + 1) (by omega), a_step_one (m + 4) (by omega)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      push_cast
      ring

end OMA.OEISA267588C2

theorem OMA.solution : type_of% @OMA.S_oeis_a267588_c2.main := by
  exact OMA.OEISA267588C2.main'
