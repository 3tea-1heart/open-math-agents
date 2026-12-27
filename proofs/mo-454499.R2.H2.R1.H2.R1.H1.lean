import OMAReductions.R_mo_454499_R2_H2_R1_H2_R1

-- Credit: @qixingyiguan
theorem OMA.solution : OMA.R_mo_454499_R2_H2_R1_H2_R1.H1 := by
  intro X _ _ _ U hcompact _ _ _ hnl
  letI : CompactSpace X := hcompact
  exact False.elim (hnl (inferInstance : LindelofSpace X))
