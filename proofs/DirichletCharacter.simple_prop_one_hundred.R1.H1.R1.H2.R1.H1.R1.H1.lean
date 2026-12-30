import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1_H1_R1

-- Step DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H2.R1.H1.R1
-- Credit: @benfavre
-- H1 := ∀ s : ℂ, s.re ≤ 0 → (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro s hle hgt _ _
  linarith

