import OMAStatements.S_oeis_a027481

-- Original Lean proof by @agchua.

open OMA.S_oeis_a027481 PowerSeries
open scoped BigOperators PowerSeries

private lemma near1 (n : ℕ) : (Nat.stirlingFirst (n + 1) n : ℚ) = ((n : ℚ) + 1) * n / 2 := by
  rw [Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two, Nat.cast_add_one]
  ring

private lemma near2 (n : ℕ) : (Nat.stirlingFirst (n + 2) n : ℚ) =
    ((n : ℚ) + 2) * (n + 1) * n * (3 * n + 5) / 24 := by
  induction n with
  | zero => norm_num [Nat.stirlingFirst]
  | succ n ih =>
    rw [Nat.stirlingFirst_succ_succ]
    push_cast
    rw [near1, ih]
    push_cast
    ring

private def P (k : ℕ) : ℚ :=
  let x : ℚ := k
  (x + 3) * (x + 2) * (x + 1) * (3 * x + 8) / 24 * (1 + (x + 3) * (x + 2)) +
    (x + 3) * (x + 2) / 2 * ((x + 2) * (x + 1) / 2) * (x + 3)

private lemma closed (m : ℕ) : a (m + 3) = P m := by
  have hz : ∑ k ∈ Finset.Icc 1 m, A (m + 3) k * A k (m + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have := (Finset.mem_Icc.mp hk).2
    simp [A, Nat.stirlingFirst_eq_zero_of_lt (show k < m + 1 by omega)]
  unfold a T
  rw [show m + 3 - 2 = m + 1 by omega, Finset.sum_Icc_succ_top (Nat.succ_pos (m + 2)),
    Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), Finset.sum_Icc_succ_top (Nat.succ_pos m), hz]
  unfold A
  rw [near1 (m + 1), near1 (m + 2), near2 (m + 1)]
  simp only [P, Nat.stirlingFirst_self, Nat.cast_one, zero_add, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma shift (k : ℕ) :
    P (k+7) - 7*P (k+6 : ℕ) + 21*P (k+5 : ℕ) - 35*P (k+4 : ℕ) +
      35*P (k+3 : ℕ) - 21*P (k+2 : ℕ) + 7*P (k+1 : ℕ) - P k = 0 := by
  unfold P
  push_cast
  ring

private lemma gf : mk P * (1 - X) ^ 7 = 23 + 54 * X + 13 * X ^ 2 := by
  rw [show ((1-X)^7 : ℚ⟦X⟧) = 1-7*X+21*X^2-35*X^3+35*X^4-21*X^5+7*X^6-X^7 by ring]
  ext (_|_|_|_|_|_|_|m) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C,
      ← map_ofNat (C : ℚ →+* _)]
  all_goals try (norm_num [P]; done)
  linear_combination shift m

theorem OMA.solution : type_of% @OMA.S_oeis_a027481.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have term (j : ℕ) (hj : j ≤ 7) : a (m + 10 - j) = P (m + (7 - j) : ℕ) := by
      rw [show m + 10 - j = (m + (7 - j)) + 3 by omega, closed]
    change a ((m + 7) + 3) = _
    rw [closed]
    simp (disch := omega) only [term, Nat.reduceSub]
    linear_combination shift m
  · have e : mk (fun n => a (n + 3)) = mk P := congrArg mk (funext closed)
    rw [e]
    linear_combination -X ^ 3 * gf
