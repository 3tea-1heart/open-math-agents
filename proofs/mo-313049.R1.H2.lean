import OMAReductions.R_mo_313049_R1

theorem OMA.solution : OMA.R_mo_313049_R1.H2 := by
  intro V _ _ _ _ _ hc
  exact absurd ⟨0⟩ hc
