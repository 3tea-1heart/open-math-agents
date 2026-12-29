import OMAReductions.R_wp_marshall_hall_s_conjecture_R1_H2_R2_H2_R1

-- Step wp-marshall-hall-s-conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction wp-marshall-hall-s-conjecture.R1.H2.R2.H2.R1
-- Credit: @yidakra
-- H1 := ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,     0 < x → 0 < y → (¬ ∃ k : ℤ, 0 < k ∧ x = k ^ 2) →     (¬ ∃ k a : ℤ, 8 ≤ k ∧ a ≠ 0 ∧ 40 * |a| ^ 3 ≤ k ^ 2 ∧ x = k ^ 2 + a) →     0 < x ^ 3 - y ^ 2 → (32 * (x ^ 3 - y ^ 2)) ^ 2 < x →     c * |(x : ℝ)| ^ ((1 : ℝ)/2 - ε) < (x : ℝ) ^ 3 - (y : ℝ) ^ 2

theorem OMA.solution : OMA.R_wp_marshall_hall_s_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro ε h1 h2
  exfalso
  linarith
