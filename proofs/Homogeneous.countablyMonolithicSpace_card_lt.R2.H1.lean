import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R2

theorem OMA.solution : OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R2.H1 := by
  intro X _ hcnt _ _ _ _
  exact hcnt.trans Cardinal.aleph0_le_continuum
