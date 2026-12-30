import OMAReductions.R_mo_65154_R1_H2_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_65154_R1_H2_R1.H1 := by
  intro k _ _ F E hFE hk
  exact False.elim ((inferInstance : Infinite k).not_finite hk)
