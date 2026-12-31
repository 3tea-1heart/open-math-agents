import OMAReductions.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1

-- Credit: @op200
-- The discriminant lies strictly between the values for 8! and 9!.
private theorem factorial_gap (N a : ℕ) (lo : 300 < N) (hi : N ≤ 600) :
    4 * a.factorial + 1 ≠ (2 * N - 1) ^ 2 := by
  by_cases h : a ≤ 8
  · apply ne_of_lt
    calc
      4 * a.factorial + 1 ≤ 4 * Nat.factorial 8 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.factorial_le h)) 1
      _ < 601 ^ 2 := by decide
      _ ≤ (2 * N - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · apply ne_of_gt
    calc
      (2 * N - 1) ^ 2 ≤ 1199 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ < 4 * Nat.factorial 9 + 1 := by decide
      _ ≤ 4 * a.factorial + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.factorial_le (by omega))) 1

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro N a lo hi _ _ heq
  exact (factorial_gap N a lo hi heq).elim
