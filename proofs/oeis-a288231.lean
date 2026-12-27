import OMAStatements.S_oeis_a288231

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a288231.lean (via LTS Wiki)

open OMA.S_oeis_a288231 PowerSeries Finset Int


theorem OMA.solution : type_of% @OMA.S_oeis_a288231.main := by
  let r : ℝ := 4 ^ (1 / 3 : ℝ)
  have : 3 / 2 < r ∧ r < 8 / 5 := by
    constructor <;> apply (Odd.pow_lt_pow (n:=3) ⟨1,rfl⟩).1 <;> norm_num [r, ← Real.rpow_mul_natCast]
  let T := (1 + X + X + X ^ 2) * denominator r
  have f k (_ : k < 5) : weight r k = (3 * (k + 1) / 2 : ℤ) := congrArg _ (floor_eq_iff.2 (by
    obtain _|_|_|_|_|k:=k <;> grind))
  have b : ∀ n > 1, coeff n T ≤ 1
    | n + 2, _ => by
      have k x := le_floor_add x r
      have j x := le_floor_add_floor x r
      simp [T, denominator, add_mul, weight]
      norm_cast
      grind [neg_one_pow_eq_or ℤ]
  refine fun m n => (n.strongRec fun n H => ?_ : 0 < a r n ∧ (∀ m < n, a r m < a r n) ∧ ∑ i ∈ range n, a r i ≤ 2 * a r n).2.1 m
  have := congr(coeff n $((eq_mul_inv_iff_mul_eq (by simp [denominator, f])).2 (rfl : _ = T)))
  have := H (n - 1)
  have := sum_le_sum (s := range (n - 4)) fun i _ => mul_le_of_le_one_left (H i (by grind)).1.le (b (n - i) (by grind))
  obtain _|_|_|_|n := n <;> simp +arith [↓coeff_mul _ T, ↓← a.eq_1, Nat.antidiagonal_eq_image', sum_range_succ, coeff_X, sq, T, denominator, add_mul, mul_assoc, f] at * <;> grind [sum_range_succ]
