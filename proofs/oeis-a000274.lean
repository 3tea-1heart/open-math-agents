import OMAStatements.S_oeis_a000274
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real Set

lemma floor_derangements (n : ℕ) :
    ⌊(n.factorial : ℝ) / exp 1⌋ = (numDerangements n : ℤ) - if Even n then 1 else 0 := by
  have hne := (show (0 : ℝ) ≠ -1 by norm_num)
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := n) hne contDiff_exp.contDiffOn
  rw [uIoo_of_ge (by norm_num : (-1 : ℝ) ≤ 0)] at ht
  have hd (k : ℕ) : iteratedDerivWithin k exp (uIcc 0 (-1)) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      contDiff_exp.contDiffAt left_mem_uIcc, iteratedDeriv_eq_iterate,
      iter_deriv_exp, exp_zero]
  have hP : taylorWithinEval exp n (uIcc 0 (-1)) 0 (-1) =
      (numDerangements n : ℝ) / n.factorial := by
    rw [taylor_within_apply, ← Int.cast_natCast, numDerangements_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h : k ≤ n := Finset.mem_range_succ_iff.mp hk
    simp only [hd, smul_eq_mul, mul_one, sub_zero]
    rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h]
    push_cast [Nat.factorial_dvd_factorial h]
    field
  rw [hP, iteratedDeriv_eq_iterate, iter_deriv_exp, sub_zero, Nat.factorial_succ] at h
  push_cast at h
  field_simp at h
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hl := exp_lt_one_iff.2 ht.2
  have he := exp_pos t
  rw [div_eq_mul_inv, ← exp_neg, Int.floor_eq_iff]
  rcases Nat.even_or_odd n with he | he <;>
    simp [he, he.neg_one_pow, pow_succ, Nat.not_even_iff_odd.2] at h ⊢ <;>
    constructor <;> (first | apply (mul_le_mul_iff_right₀ hp).mp | apply (mul_lt_mul_iff_right₀ hp).mp) <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a000274.main := by
  rintro (_|k) hn
  · omega
  unfold OMA.S_oeis_a000274.a
  rw [Nat.succ_sub_one, floor_derangements, floor_derangements, numDerangements_succ]
  rcases Nat.even_or_odd k with he | he <;> simp [he, he.neg_one_pow, Nat.not_even_iff_odd.2] <;> ring
