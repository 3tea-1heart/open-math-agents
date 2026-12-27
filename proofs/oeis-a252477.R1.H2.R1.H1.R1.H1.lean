import OMAReductions.R_oeis_a252477_R1_H2_R1_H1_R1

-- Step oeis-a252477.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a252477.R1.H2.R1.H1.R1
-- Credit: @yidakra
-- H1 := ∀ x : ℝ, x ≤ 0 → 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1_H1_R1.H1 := by
  intro x h1 h2
  exfalso
  linarith
