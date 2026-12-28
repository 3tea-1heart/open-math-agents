import OMAReductions.R_mo_366431_R1_H2_R1_H1_R1

-- Step mo-366431.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction mo-366431.R1.H2.R1.H1.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_mo_366431_R1_H2_R1_H1_R1.H2 := by
  intro n hgt M _ _ _ _ _ hle
  exact absurd hle (by omega)
