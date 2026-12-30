import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1

-- Step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R2.H2.R2.H1.R1.H2: hypothesis H2 of reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R2.H2.R2.H1.R1
-- Credit: @Stewasev
-- H2 := ∀ d n : ℕ, 300 < d → (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →   ¬ ∃ (t : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (d + 1))),     (∀ i, |t i| ≤ 1/2 ∧ t i ^ 2 + ‖z i‖ ^ 2 = 1) ∧     ∀ i j, i ≠ j → t i * t j + ⟪z i, z j⟫_ℝ ≤ 1/2

theorem OMA.solution : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2_H1_R1.H2 := by
  intro d n hd hcase
  omega
