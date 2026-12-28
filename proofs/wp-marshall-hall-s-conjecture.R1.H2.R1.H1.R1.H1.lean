import OMAReductions.R_wp_marshall_hall_s_conjecture_R1_H2_R1_H1_R1

-- Step wp-marshall-hall-s-conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction wp-marshall-hall-s-conjecture.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, 1 ≤ x → 0 < y →     (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) → 0 < y ^ 2 - x ^ 3 → y ^ 2 - x ^ 3 < x →     c * (x : ℝ) ^ ((1 : ℝ) / 2 - ε) < (y : ℝ) ^ 2 - (x : ℝ) ^ 3

theorem OMA.solution : OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
