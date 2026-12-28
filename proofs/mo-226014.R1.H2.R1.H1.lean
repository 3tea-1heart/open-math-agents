import OMAReductions.R_mo_226014_R1_H2_R1

-- Step mo-226014.R1.H2.R1.H1: hypothesis H1 of reduction mo-226014.R1.H2.R1
-- Credit: @gabrielezed
-- H1 := ∀ s : ℂ, s.re ≤ 0 → 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

theorem OMA.solution : OMA.R_mo_226014_R1_H2_R1.H1 := by
  intro s hle hgt _
  linarith

