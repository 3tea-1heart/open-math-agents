import OMAReductions.R_mo_278309_R2

-- Step mo-278309.R2.H1: hypothesis H1 of reduction mo-278309.R2
-- Credit: @leoderuelle

theorem OMA.solution : OMA.R_mo_278309_R2.H1 := by
  intro ε hlt hgt
  exact False.elim (not_lt_of_gt hgt hlt)
