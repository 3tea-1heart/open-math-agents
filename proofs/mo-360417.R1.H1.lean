import OMAReductions.R_mo_360417_R1

theorem OMA.solution : OMA.R_mo_360417_R1.H1 := by
  intro p hmod hp h5
  have h2 := (Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr hmod)
  omega
