import OMAReductions.R_wp_orchard_planting_problem_R2_H2_R1_H2_R1

-- Step wp-orchard-planting-problem.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction wp-orchard-planting-problem.R2.H2.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ P : Finset Plane, P.card ≤ 10 → 20 ≤ P.card →     ¬ Collinear ℝ (P : Set Plane) →     threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

-- Source: https://lefttosolve.com/r/151489#reductions/wp-orchard-planting-problem.R2.H2.R1.H2.R1.lean
-- The parent's lower bound already puts all point sets in H2.
theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R2_H2_R1_H2_R1.H1 := by
  intro P small large
  exact False.elim ((by decide : ¬ (20 : ℕ) ≤ 10) (large.trans small))
