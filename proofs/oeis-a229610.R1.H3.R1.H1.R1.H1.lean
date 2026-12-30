import OMAReductions.R_oeis_a229610_R1_H3_R1_H1_R1

-- Step oeis-a229610.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a229610.R1.H3.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ x : ℝ, x ≤ 0 → 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

theorem OMA.solution : OMA.R_oeis_a229610_R1_H3_R1_H1_R1.H1 := by
  intro x h1 h2
  exfalso
  linarith
