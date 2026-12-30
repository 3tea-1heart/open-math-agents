import OMAReductions.R_every_real_k_below_random_R1_H3_R1

theorem OMA.solution : OMA.R_every_real_k_below_random_R1_H3_R1.H1 := by
  intro U _ x hrand _
  exact ⟨x, hrand, 0, fun n => by simp⟩
