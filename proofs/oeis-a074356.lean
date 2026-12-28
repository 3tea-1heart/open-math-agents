import OMAStatements.S_oeis_a074356
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a074356 PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a074356.main := by
  let c (j n : ℕ) : ℤ := (nu 1 3 n).coeff j
  let s (j : ℕ) : ℤ⟦X⟧ := mk (c j)
  let d : ℤ⟦X⟧ := 1 - C 1 * X - C 3 * X ^ 2
  have step (j n : ℕ) (hn : j ≤ n) :
      c j (n + 2) = 1 * c j (n + 1) + 3 * ∑ i ∈ Finset.range (j + 1), c (j - i) n := by
    change (Polynomial.C 1 * nu 1 3 (n + 1) + Polynomial.C 3 * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu 1 3 n).coeff j = _
    rw [mul_assoc (Polynomial.C 3), Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 2
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i hi => by
      simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn, c]
  have cx (f : ℤ⟦X⟧) (n : ℕ) : coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
    simpa using coeff_X_pow_mul' f 1 n
  have ids : d * s 0 = 1 ∧ d * s 1 = C 3 * (X ^ 2 * (s 0 - 1)) ∧
      d * s 2 = C 3 * (X ^ 2 * (s 1 + s 0 - 1 - C 1 * X)) := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      ext n
      simp only [d, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, cx, coeff_X_pow_mul',
        coeff_one, s, coeff_mk, coeff_X]
      by_cases h : n < 4
      · interval_cases n <;>
          norm_num [c, nu, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
            Polynomial.coeff_mul, Finset.sum_range_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
        simp (disch := omega) only [if_neg, if_pos, Nat.reduceSubDiff]
        have t0 := step 0 (k+2) (by omega)
        have t1 := step 1 (k+2) (by omega)
        have t2 := step 2 (k+2) (by omega)
        norm_num [Finset.sum_range_succ, add_assoc] at t0 t1 t2
        omega
  have hgf : (1-X-3*X^2 : ℤ⟦X⟧)^3 * mk a = 3*X^4*(2-3*X)*(2+4*X+3*X^2) := by
    change (1-X-3*X^2 : ℤ⟦X⟧)^3 * s 2 = _
    obtain ⟨h0, h1, h2⟩ := ids
    linear_combination (norm := (simp only [d,map_one,map_ofNat]; ring))
      d^2 * h2 + (3*X^2*d) * h1 + (3*X^2*(d+3*X^2)) * h0
  refine ⟨hgf, fun n hn => ?_⟩
  have h := hgf
  rw [show (1-X-3*X^2 : ℤ⟦X⟧)^3 =
      1 - C 3 * X^1 - C 6 * X^2 + C 17 * X^3 + C 18 * X^4 - C 27 * X^5 - C 27 * X^6 by norm_num; ring,
    show (3*X^4*(2-3*X)*(2+4*X+3*X^2) : ℤ⟦X⟧) =
      C 12 * X^4 + C 6 * X^5 - C 18 * X^6 - C 27 * X^7 by norm_num; ring] at h
  have hc := congrArg (coeff n) h
  simp (disch := omega) only [if_pos, if_neg, sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at hc
  omega
