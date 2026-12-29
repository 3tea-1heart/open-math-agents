import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1

-- Step OeisA234642.conjecture.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA234642.conjecture.R2.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Stewasev
-- H1 := ∀ x r : ℕ, x ≤ 300 → 4000 ≤ x → (r = 1 ∨ r = 5) →     (x : ℝ) / (2 * Real.log x) <       (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ)

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x r h1 h2
  omega
