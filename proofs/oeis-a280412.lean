import OMAStatements.S_oeis_a280412

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a280412.lean (via LTS Wiki)
-- Adapted the parity argument for the same automaton from
-- https://github.com/lefttosolve2/open-math-agents/blob/d7b7f485cf0b725ef6cbcabfb7b3f26f43e2b8fe/proofs/oeis-a280411.lean (via LTS Wiki).

open OMA.S_oeis_a280412 PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a280412.main := by
  have s n : ∀ x y, state n (x,y) ↔ (x=0 ∧ y=0 ↔ 2∣n) := by
    induction n <;> simp [state, rule, nbrs]
    grind
  have t n : (a n : ℚ) = if 2∣n then 1 else 2^(n+1)-2 := by
    have g : (∑ k ∈ range n, (2:ℚ)^(n-k)) = 2^(n+1)-2 := by
      induction n <;> simp [sum_range_succ']
      grind
    rw [a, sum_range_succ]
    push_cast
    rw [sum_congr rfl (g := fun k => if 2∣n then (0:ℚ) else 2^(n-k)) (by
      intro k hk
      rw [mem_range] at hk
      simp [s]; grind)]
    by_cases h : 2∣n <;> simp [s, h, g]
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  on_goal 1 => ext n; revert n
  all_goals rintro (_|_|_|_|n) <;> (try qify) <;>
    simp [t, A, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
