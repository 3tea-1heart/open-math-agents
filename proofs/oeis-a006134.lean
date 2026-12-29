import OMAStatements.S_oeis_a006134
import Mathlib

open OMA.S_oeis_a006134 Polynomial

theorem P_closed (m : ℕ) : P m = ∑ i ∈ Finset.range (m / 2 + 1), X ^ i * (1 + X) ^ (m - 2 * i) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    show (1 + X) * P m + (if (m + 1) % 2 = 0 then X ^ ((m + 1) / 2) else 0) = _
    rw [ih, Finset.mul_sum, Finset.sum_congr rfl fun i hi => show (1 + X : ℕ[X]) * (X ^ i * (1 + X) ^ (m - 2 * i)) = X ^ i * (1 + X) ^ (m + 1 - 2 * i) by
      rw [show m + 1 - 2 * i = m - 2 * i + 1 by simp at hi; omega, pow_succ]; ring]
    split_ifs
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega, Finset.sum_range_succ _ (m / 2 + 1),
        show m + 1 - 2 * (m / 2 + 1) = 0 by omega, pow_zero, mul_one]
    · rw [show (m + 1) / 2 = m / 2 by omega, add_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a006134.main := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · unfold T013580 a
    simp only [Nat.add_sub_cancel, P_closed, finset_sum_coeff]
    rw [show 2*n/2 = n by omega, ← Finset.sum_range_reflect (fun k => Nat.choose (2*k) k)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    rw [coeff_X_pow_mul', if_pos (by omega), coeff_one_add_X_pow, Nat.mul_sub]
    simp
  · unfold T231147 R a
    simp only [Nat.add_sub_cancel, finset_sum_coeff]
    rw [Finset.sum_congr rfl fun j hj => show (X ^ (2 * n - j) * (1 + X ^ 2) ^ j : ℕ[X]).coeff (2 * n) =
        if 2 ∣ j then Nat.choose j (j / 2) else 0 by
      simp at hj; rw [coeff_X_pow_mul', if_pos (by omega), show ((1 + X ^ 2) ^ j : ℕ[X]) = expand ℕ 2 ((1 + X) ^ j) by simp,
        coeff_expand (by norm_num), coeff_one_add_X_pow, show 2 * n - (2 * n - j) = j by omega]; simp]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => 2*i) ?_ ?_ ?_ ?_
    · simp
    · intros; omega
    · simp only [Finset.mem_filter, Finset.mem_range]
      intro j hj
      exact ⟨j/2, by omega, by omega⟩
    · simp
