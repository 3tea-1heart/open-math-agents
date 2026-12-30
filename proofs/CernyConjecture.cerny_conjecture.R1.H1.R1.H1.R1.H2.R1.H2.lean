import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1_H2_R1

-- Step CernyConjecture.cerny_conjecture.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction CernyConjecture.cerny_conjecture.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- The large-state branch retains the parent condition of exactly six states.

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro α σ _ M hlarge hsix
  rw [hsix] at hlarge
  exact False.elim ((by decide : ¬ (10 < 6)) hlarge)
