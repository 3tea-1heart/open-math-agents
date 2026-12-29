import OMAStatements.S_oeis_a273315

-- Source: https://oeis.org/A273315
-- First proof by @justusklocke-cloud in PR #27904.
-- Here we count just the new border, without enumerating the holes inside.

open OMA.S_oeis_a273315 PowerSeries Finset

-- The initial seed cannot affect these cells in two steps.
private lemma outside (x y : ℤ) (h : ¬ (-2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2)) :
    cell 643 2 x y = true := by
  simp (disch := omega) only [cell, decide_eq_false]
  decide

-- It suffices to compare stages two and three in a 7 × 7 window.
-- Farther out, the cell and its four neighbors were all on at stage two.
set_option maxHeartbeats 2000000 in
private lemma stable (n : ℕ) (hn : 2 ≤ n) : cell 643 n = cell 643 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [cell.eq_2 643 n, ih]
    change cell 643 (2 + 1) = cell 643 2
    funext x y
    by_cases h : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
    · let L : List ℤ := [-3, -2, -1, 0, 1, 2, 3]
      have test : ∀ i ∈ L, ∀ j ∈ L, cell 643 3 i j = cell 643 2 i j := by
        unfold L
        decide +kernel
      exact test x (by simp [L]; omega) y (by simp [L]; omega)
    · rw [cell]
      simp (disch := omega) only [outside]
      decide

-- Peel off the last and first row and column. Only this frame contributes.
private lemma frame (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = 8 * (1 + (n : ℚ)) := by
  unfold a onCount
  rw [stable (n + 1) (by omega), stable n hn, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
  simp only [sum_range_succ _ (2 * n + 1 + 1), sum_range_succ' _ (2 * n + 1)]
  simp (disch := omega) only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    add_sub_add_right_eq_sub, outside, if_true, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, mul_one]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a273315.main := by
  have recu (n : ℕ) (hn : 4 ≤ n) :
      (a n : ℚ) = 2 * a (n - 1) - a (n - 2) := by
    rw [frame n (by omega), frame (n - 1) (by omega), frame (n - 2) (by omega)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    ring
  refine ⟨frame, recu, ?_⟩
  -- After multiplying by (1 - X)² the recurrence cancels all terms from degree four on.
  have first : a 0 = 4 := by decide +kernel
  have second : a 1 = 12 := by decide +kernel
  have shift (p : PowerSeries ℚ) (n : ℕ) : coeff n (p * X) =
      if 1 ≤ n then coeff (n - 1) p else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' p 1 n
  rw [show (1 - X) ^ 2 = 1 - X - X + (X : PowerSeries ℚ) ^ 2 by ring,
      mul_add, mul_sub, mul_sub, mul_one, show (4 : PowerSeries ℚ) = C 4 by simp only [map_ofNat]]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X_pow, coeff_X, shift,
    coeff_mul_X_pow', coeff_mk]
  by_cases h : 4 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recu n h]
  · interval_cases n <;> norm_num [first, second, frame]
