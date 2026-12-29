import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R4

theorem OMA.solution : OMA.R_Kourovka_1_40_kourovka_1_40_R4.H2 := by
  intro G _ _ _ hc
  exact absurd ⟨1⟩ hc
