import OMAStatements.S_oeis_a025184

/-!
# Proof of OEIS A025184 (Mathar's recurrence for A025177 diagonal)

We prove R. J. Mathar's conjectured 4th-order holonomic recurrence for `OMA.S_oeis_a025184.a`,
where `a n = T (2 * n) n` and `T` is the array A025177 with rows `[1]`, `[1, 0, 1]`, and
trinomial recursion `T (m + 2) k = T (m + 1) k + T (m + 1) (k - 1) + T (m + 1) (k - 2)`.

## Method
For `m ≥ 1`, `T m k` is the coefficient `[X^k]` of `Q^(m - 1) * (1 + X^2)` in `Polynomial ℤ`,
where `Q = 1 + X + X^2`. Thus for `n ≥ 1`, `a n = [X^n] (Q^(2n - 1) * (1 + X^2))`.
For any polynomial `G : Polynomial ℤ` and any `n : ℕ`, the operator `X * G' - n * G` has
coefficient `0` at `X^n`. Taking `G = R(n, X) * Q^(2n - 8)` for an explicit degree-16 integer
polynomial certificate `R(n, X)` (quadratic in `n`) yields an exact polynomial identity in
`Polynomial ℤ` whose `[X^n]` coefficient is Mathar's recurrence for all `n ≥ 5`. The single
boundary case `n = 4` (which uses `a 0 = 1`) is verified directly.
-/

namespace A025184Proof

open OMA.S_oeis_a025184 Polynomial

private noncomputable abbrev Q : Polynomial ℤ := 1 + X + X ^ 2

private lemma T_eq_coeff (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    T m k = (Q ^ (m - 1) * (1 + X ^ 2)).coeff k := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, coeff_add, coeff_one, coeff_X_pow]
    unfold T
    by_cases h0 : k = 0
    · subst h0; simp
    · omega
  | succ m hm ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [T, Nat.add_sub_cancel, pow_succ, mul_right_comm (Q ^ j)]
    rw [show Q ^ j * (1 + X ^ 2) * Q = Q ^ j * (1 + X ^ 2) * (1 + X ^ 1 + X ^ 2) by simp [Q],
      mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow']
    simp only [ih, Nat.add_sub_cancel]

private lemma a_eq_coeff (n : ℕ) (hn : 1 ≤ n) :
    a n = (Q ^ (2 * n - 1) * (1 + X ^ 2)).coeff n := by
  unfold a
  exact T_eq_coeff (2 * n) (by omega) n

private lemma coeff_X_mul_derivative_sub (G : Polynomial ℤ) (n : ℕ) :
    (X * derivative G - C (n : ℤ) * G).coeff n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_sub, mul_comm X, coeff_mul_X, coeff_derivative, coeff_C_mul]
    push_cast
    ring

private lemma derivative_Q : derivative Q = 1 + 2 * X := by simp

private def P0 (n : ℤ) : ℤ := 33 * n * (3 * n - 1) * (3 * n - 2)
private def P1 (n : ℤ) : ℤ := 11 * (2047 * n ^ 3 - 10725 * n ^ 2 + 17192 * n - 8520)
private def P2 (n : ℤ) : ℤ := 9 * (-4397 * n ^ 3 - 10169 * n ^ 2 + 110500 * n - 145368)
private def P3 (n : ℤ) : ℤ := -54 * (2 * n - 5) * (5353 * n ^ 2 - 33313 * n + 53904)
private def P4 (n : ℤ) : ℤ := -115668 * (2 * n - 5) * (2 * n - 7) * (n - 4)

private noncomputable def R (n : ℤ) : Polynomial ℤ :=
  C (-66 + 297 * n - 297 * n ^ 2) +
  C (-94248 + 97834 * n - 25190 * n ^ 2) * X +
  C (-1265712 + 824969 * n - 132599 * n ^ 2) * X ^ 2 +
  C (-583000 + 237674 * n - 2767 * n ^ 2) * X ^ 3 +
  C (1256740 - 1215069 * n + 303013 * n ^ 2) * X ^ 4 +
  C (3819024 - 3160342 * n + 716329 * n ^ 2) * X ^ 5 +
  C (7752004 - 6020443 * n + 1273311 * n ^ 2) * X ^ 6 +
  C (7459184 - 6029988 * n + 1348263 * n ^ 2) * X ^ 7 +
  C (6566112 - 5424282 * n + 1236150 * n ^ 2) * X ^ 8 +
  C (3763464 - 3395250 * n + 845592 * n ^ 2) * X ^ 9 +
  C (1787928 - 1732486 * n + 464726 * n ^ 2) * X ^ 10 +
  C (648384 - 696542 * n + 208967 * n ^ 2) * X ^ 11 +
  C (185482 - 206492 * n + 69916 * n ^ 2) * X ^ 12 +
  C (33704 - 42504 * n + 18491 * n ^ 2) * X ^ 13 +
  C (792 - 3443 * n + 3443 * n ^ 2) * X ^ 14 +
  C (176 - 770 * n + 759 * n ^ 2) * X ^ 15 +
  C (22 - 99 * n + 99 * n ^ 2) * X ^ 16

private lemma poly_cert (n : ℤ) :
    X * Q * derivative (R n) + (C (2 * n - 8) * X * (1 + 2 * X) - C n * Q) * R n =
      C (P0 n) * (X ^ 0 * (Q ^ 8 * (1 + X ^ 2))) +
      C (P1 n) * (X ^ 1 * (Q ^ 6 * (1 + X ^ 2))) +
      C (P2 n) * (X ^ 2 * (Q ^ 4 * (1 + X ^ 2))) +
      C (P3 n) * (X ^ 3 * (Q ^ 2 * (1 + X ^ 2))) +
      C (P4 n) * (X ^ 4 * (Q ^ 0 * (1 + X ^ 2))) := by
  unfold R Q P0 P1 P2 P3 P4
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

private lemma coeff_X_pow_mul (k n : ℕ) (hk : k ≤ n) (F : Polynomial ℤ) :
    (X ^ k * F).coeff n = F.coeff (n - k) := by
  rw [mul_comm, coeff_mul_X_pow']
  simp [hk]

private lemma recurrence_ge5 (n : ℕ) (hn : 5 ≤ n) :
    P0 n * a n + P1 n * a (n - 1) + P2 n * a (n - 2) + P3 n * a (n - 3) + P4 n * a (n - 4) = 0 := by
  let G : Polynomial ℤ := R n * Q ^ (2 * n - 8)
  have hG : X * derivative G - C (n : ℤ) * G =
      Q ^ (2 * n - 9) *
        (X * Q * derivative (R n) + (C (2 * (n : ℤ) - 8) * X * (1 + 2 * X) - C (n : ℤ) * Q) * R n) := by
    have hpow : Q ^ (2 * n - 8) = Q ^ (2 * n - 9) * Q := by
      rw [← pow_succ, show 2 * n - 9 + 1 = 2 * n - 8 by omega]
    have hcast : ((2 * n - 8 : ℕ) : ℤ) = 2 * (n : ℤ) - 8 := by omega
    simp only [G, derivative_mul, derivative_pow, derivative_Q,
      show 2 * n - 8 - 1 = 2 * n - 9 by omega, hcast]
    rw [hpow]
    ring
  have term (p : ℤ) (k j : ℕ) (hk : k ≤ 4) (hj : 2*k+j = 8) :
      (Q ^ (2*n-9) * (C p * (X ^ k * (Q ^ j * (1 + X ^ 2))))).coeff n =
        p * a (n-k) := by
    rw [mul_left_comm _ (C p), coeff_C_mul, mul_left_comm _ (X ^ k),
      A025184Proof.coeff_X_pow_mul k n (by omega), ← mul_assoc, ← pow_add,
      show 2*n-9+j = 2*(n-k)-1 by omega, a_eq_coeff (n-k) (by omega)]
  have hzero := coeff_X_mul_derivative_sub G n
  rw [hG, poly_cert, mul_add, mul_add, mul_add, mul_add,
      coeff_add, coeff_add, coeff_add, coeff_add,
      term _ 0 8 (by decide) rfl,
      term _ 1 6 (by decide) rfl,
      term _ 2 4 (by decide) rfl,
      term _ 3 2 (by decide) rfl,
      term _ 4 0 (by decide) rfl] at hzero
  exact hzero

private lemma recurrence_4 :
    P0 4 * a 4 + P1 4 * a 3 + P2 4 * a 2 + P3 4 * a 1 + P4 4 * a 0 = 0 := by
  decide

end A025184Proof

open A025184Proof OMA.S_oeis_a025184 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a025184.main := by
  intro n hn
  have h : P0 n * a n + P1 n * a (n - 1) + P2 n * a (n - 2) + P3 n * a (n - 3) + P4 n * a (n - 4) = 0 := by
    by_cases h5 : 5 ≤ n
    · exact recurrence_ge5 n h5
    · have hn4 : n = 4 := by omega
      subst hn4
      exact recurrence_4
  unfold P0 P1 P2 P3 P4 at h
  linarith
