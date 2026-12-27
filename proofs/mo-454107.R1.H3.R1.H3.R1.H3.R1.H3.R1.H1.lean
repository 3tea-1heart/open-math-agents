import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Credit: @cenyejinxi
open Finset

private lemma triangle (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (N+1), ∑ m ∈ Icc k N, g k m =
      ∑ m ∈ range (N+1), ∑ k ∈ range (m+1), g k m :=
  sum_comm' fun _ _ => by simp only [mem_range, mem_Icc]; omega

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  unfold OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1
  intro L N p u c
  have M (s : ℝ) :
      ∑ k ∈ range (N+1), s^k * (∑ m ∈ Icc k N, (m.factorial : ℝ) * m.choose k * p m) * L k u =
      ∑ m ∈ range (N+1), p m * m.factorial * ∑ j ∈ range (m+1),
        (-1)^j * s^j * m.choose j * (s+1)^(m-j) * u^j / j.factorial := by
    simp only [L, mul_sum, sum_mul, sum_comm (s := range _), triangle]
    refine sum_congr rfl fun m _ => ?_
    rw [← triangle]
    refine sum_congr rfl fun j hj => ?_
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.sub_add_comm (mem_range_succ_iff.1 hj)]
    simp only [add_pow, one_pow, mul_one, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun r _ => ?_
    have h : (m.choose (j+r) : ℝ) * (j+r).choose j = m.choose j * (m-j).choose r := by
      rw [← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left, Nat.cast_mul]
    linear_combination s^(j+r) * m.factorial * p m * (-1)^j * u^j / j.factorial * h
  simp only [c, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, M]
  constructor <;> refine sum_congr rfl fun m _ => ?_
  · rw [sum_range_succ, sum_eq_zero]
    · simp
      field_simp
    · intro j hj
      simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hj))]
  · simp only [L, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [div_pow, ← pow_sub_mul_pow (2 : ℝ) (mem_range_succ_iff.1 hj)]
    field_simp
    ring
