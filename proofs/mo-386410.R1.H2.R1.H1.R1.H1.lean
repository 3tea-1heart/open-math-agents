import OMAReductions.R_mo_386410_R1_H2_R1_H1_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_386410_R1_H2_R1_H1_R1.H1 := by
  intro k K _ _ _ _ _ hk
  exact False.elim ((inferInstance : Infinite k).not_finite hk)
