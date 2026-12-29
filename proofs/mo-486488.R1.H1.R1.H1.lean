import OMAReductions.R_mo_486488_R1_H1_R1

theorem OMA.solution : OMA.R_mo_486488_R1_H1_R1.H1 := by
  intro Γ _ htop hnc
  subst htop
  exact (hnc ⟨1, by norm_num, le_top⟩).elim
