import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Credit: @xterLeVrai (shortening)

open Finset Polynomial

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H3_R1.H1 := by
  intro m M A h
  -- Count the complementary index: even below the diagonal the formula is valid.
  let W (j i : ℕ) : ℝ := (m - j).choose (m - i)
  let B (i : ℕ) : Polynomial ℝ := X ^ i * (1 - X) ^ (m - i)
  let b (i : ℕ) := (∑ j ∈ range (m + 1), M j * W j i) - A * W 0 i
  refine ⟨fun i ↦ b i, ?_, ?_⟩
  · intro i
    have hp : 0 < W 0 i := by
      simp only [W, Nat.sub_zero]
      exact_mod_cast Nat.choose_pos (Nat.sub_le m i)
    have hterm (j : ℕ) :
        -max (-M (j+1)) 0 * W 0 i ≤ M (j+1) * W (j+1) i := by
      have hw : W (j+1) i ≤ W 0 i := by
        simp only [W, Nat.sub_zero]
        exact_mod_cast Nat.choose_le_choose (m - i.val) (Nat.sub_le m (j+1))
      exact (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr (le_max_right _ _))).trans
        (mul_le_mul_of_nonneg_right (neg_le.mpr (le_max_left _ _)) (by unfold W; positivity))
    have hs := sum_le_sum (s := range m) (fun j _ ↦ hterm j)
    rw [← sum_mul, sum_neg_distrib] at hs
    change 0 < b i
    dsimp only [b]
    rw [sum_range_succ']
    nlinarith only [hs, mul_lt_mul_of_pos_right h hp]
  · have expand (j : ℕ) (hj : j ≤ m) (a : ℝ) :
        C a * X ^ j = ∑ i ∈ range (m+1), C (a * W j i) * B i := by
      rw [← sum_range_add_sum_Ico _ (show j ≤ m+1 by omega),
          sum_eq_zero (s := range j) (fun i hi ↦ by
            have := mem_range.mp hi
            simp [W, Nat.choose_eq_zero_of_lt (show m-j < m-i by omega)]),
          zero_add, sum_Ico_eq_sum_range, show m+1-j = m-j+1 by omega,
          ← mul_one (C a * X ^ j), ← bernsteinPolynomial.sum ℝ (m-j), mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [W, B, Nat.sub_add_eq, Nat.choose_symm (show i ≤ m-j by omega),
        bernsteinPolynomial, pow_add, map_mul, C_eq_natCast]
      ring
    have hc := expand 0 (Nat.zero_le m) A
    rw [pow_zero, mul_one] at hc
    simp only [mul_assoc]
    change _ = ∑ i : Fin (m + 1), (fun k : ℕ ↦ C (b k) * B k) i
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ C (b k) * B k), hc,
      sum_congr rfl (fun j hj ↦ expand j (Nat.le_of_lt_succ (mem_range.mp hj)) (M j)),
      sum_comm, ← sum_sub_distrib]
    simp only [b, map_sub, map_sum, sub_mul, sum_mul]
