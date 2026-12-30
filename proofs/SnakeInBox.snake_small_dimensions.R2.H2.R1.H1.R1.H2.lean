import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1

-- Step SnakeInBox.snake_small_dimensions.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction SnakeInBox.snake_small_dimensions.R2.H2.R1.H1.R1
-- Credit: @s618392
-- H2 := ∀ k : ℕ, 150 < k → k ≤ 300 → k < 9 → LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1.H2
  first
  | decide
  | (intros; omega)
  | (intros; simp only [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; norm_num at *; done)
  | (intros; norm_num at * <;> omega)
  | (intros; simp_all; done)
  | (intros; simp_all <;> omega)
  | (intros; contradiction)
  | (intros; exfalso; omega)
  | (intros; norm_num [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; simp_all [Nat.odd_iff, Nat.even_iff] <;> omega)
  | (intros; linarith)
  | (intros; nlinarith)
  | (intros; positivity)
  | (intros; tauto)
  | (intros; subst_vars; decide)
  | trivial
  | (intros; rfl)
  | (intros; aesop; done)
