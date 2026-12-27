import OMAReductions.R_mo_433449_R1_H3_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_433449_R1_H3_R1.H1 := by
  intro W _ comm _ _ _ noncomm
  exact False.elim (noncomm comm)
